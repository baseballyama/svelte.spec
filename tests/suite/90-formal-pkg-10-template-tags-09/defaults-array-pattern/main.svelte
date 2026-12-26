{#snippet f(a, [b] = [a], { c }, [d] = [c + 1])}<i>{a} {b} {c} {d}</i>{/snippet}{@render f(1, undefined, { c: 2 })}{@render f(1, [3], { c: 4 }, [5])}
