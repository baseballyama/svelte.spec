<script>
	let a = $state(9);
	let b = $state(0);
	let s = $state('a');
	let f = $state(false);
	let xs = $state([2, 5, 4, 3, 1]);
	let os = $state([]);
	let o = $state({ id: 5, t: 'a' });
	let tag = $state('div');
	const steps = [
		() => { a = 8; b = 8; xs = [1, 4]; os = [{ id: 3, t: 'x y' }]; o = { id: 9, t: 'b' }; },
		() => { s = 'x y'; f = true; xs = [6, 1, 5, 4]; },
		() => { a = 4; b = 7; xs = [5, 1, 2, 4]; os = [{ id: 3, t: 'q' }]; tag = 'svg'; },
		() => { a = 2; b = 0; os = [{ id: 3, t: 'q' }, { id: 9, t: 'n' }]; o = null; tag = null; },
	];
	let step = 0;
</script>

<output><span>v {a % 3}</span><span>n: {a + 3 % 2 === 0}</span>{f ? null : b + 3}</output>
<button onclick={() => steps[step++]()}>next</button>
