{#snippet f(a = 1, { b } = { b: 2 }, [c] = [3])}<p>{a}{b}{c}</p>{/snippet}
{@render f()}{@render f(4, { b: 5 }, [6])}
