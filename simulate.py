import os, json
import numpy as np
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

OUT_DIR = os.path.dirname(os.path.abspath(__file__))

def sim(r, K, x0, steps=40):
    xs = [x0]
    for _ in range(steps):
        x = xs[-1]
        xs.append(x + r * x * (1 - x / K))
    return np.array(xs)

def main():
    K = 1000.0
    t = np.arange(41)
    fig, ax = plt.subplots(figsize=(8.0, 4.4), dpi=150)
    for r, col in [(0.25, "#2ca02c"), (0.6, "#1f77b4"), (1.0, "#ff7f0e")]:
        xs = sim(r, K, 50.0, 40)
        ax.plot(t, xs, color=col, linewidth=2.2, label=f"r = {r:.2f} (итог: {xs[-1]:.1f})")
    ax.axhline(K, color="#d62728", linestyle="--", label="Ёмкость среды K = 1000")
    ax.set_xlabel("Шаг времени t")
    ax.set_ylabel("Численность популяции x(t)")
    ax.set_title("Дискретный логистический рост (0 ≤ x ≤ K)")
    ax.grid(True, linestyle=":", alpha=0.5)
    ax.legend()
    plt.tight_layout()
    plt.savefig(os.path.join(OUT_DIR, "logistic_growth.png"))
    plt.close(fig)

    rng = np.random.default_rng(42)
    violations = 0
    for _ in range(10000):
        r = float(rng.uniform(0.01, 1.0))
        k = float(rng.uniform(10.0, 5000.0))
        x = float(rng.uniform(0.0, k))
        xn = x + r * x * (1 - x / k)
        if xn < x - 1e-12 or xn > k + 1e-12:
            violations += 1
    out = {"monte_carlo": {"N": 10000, "violations": violations}}
    json.dump(out, open(os.path.join(OUT_DIR, "results.json"), "w", encoding="utf-8"), indent=2)
    print(json.dumps(out))

if __name__ == "__main__":
    main()
