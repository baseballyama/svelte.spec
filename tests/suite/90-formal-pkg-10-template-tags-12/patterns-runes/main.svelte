<script>
	const initial = (value) => value;
	let o = $state(initial({ x: 1, y: [2, 3] }));
	const log = (label, value) => {
		console.log(label);
		return value;
	};
</script>

{let { x, y: [y = x, z = y + 1, w = z] } = $state(o)}{let { x: X, y: [Y = X, Z = Y + 1, ...V] } = $derived(log('X', o)), [T = x] = $derived([y])}<p>{x}|{y}|{z}|{w}</p><p>{X}|{Y}|{Z}|{V.length}|{T}</p><button onclick={() => { x = x + 10; }}>x</button><button onclick={() => { y = undefined; z = x; }}>y</button><button onclick={() => { o = { x: 5, y: [undefined, 6, 7, 8] }; }}>o</button><button onclick={() => { o = { x: 4, y: [] }; }}>p</button>
