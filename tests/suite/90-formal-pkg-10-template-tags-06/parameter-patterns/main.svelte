<script>
	const probe = (v) => () => {
		console.log('+' + v);
		return () => console.log('-' + v);
	};
	let n = $state(1);
	let o = $state({ x: 1, y: [2, 3] });
	let u = $state(undefined);
</script>

{#snippet s(a, b = a + n, { x, y: [y, z = 'z'], w = a } = { x: 'd', y: ['e'] })}<i>{a},{b},{x},{y},{z},{w}</i>{/snippet}
{@render s(n)}{@render s(n, u, o)}{@render s(n, 5, { x: n, y: [n], w: 0 })}<button onclick={() => { n += 1 }}>x</button><button onclick={() => { u = 'u' }}>x</button><button onclick={() => { o = { x: 'o', y: ['p'] } }}>x</button>
