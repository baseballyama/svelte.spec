{const { a, b: [c, ...rest] } = { a: 1, b: [2, 3, 4] }, d = a + c}
{let x = $state(2), y = $derived(x * 3)}
<button onclick={() => x++}>{a} {c} {rest.join(',')} {d} {y}</button>
