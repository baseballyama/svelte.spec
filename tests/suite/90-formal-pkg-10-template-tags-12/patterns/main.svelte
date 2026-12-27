<script>
	const initial = (value) => value;
	let n = $state(initial(1));
	let o = $state(initial({ x: 1, k1: {}, y: 'Y', z: 'Z' }));
	let xs = $state(initial(['p', 'q', 'r', 's']));
</script>

<p>{a}|{b}|{r.z}{r.y}{r.x}|{c}{d}{e}{f}|{g}|{h}</p>{const { x: a, ['k' + n]: { y: b = a + 1 }, ...r } = o, [c, , d = c, ...[e, f = d + e]] = xs, { length: g, [g - 1]: h } = [a, b, d]}<button onclick={() => { n = 2; o = {}; xs = []; }}>all</button>{#if n === 2}{const { a = 'A', b = a + b2 } = o, b3 = a + b}<p>{a}{b}{b3}</p>{/if}{const b2 = 'B'}
