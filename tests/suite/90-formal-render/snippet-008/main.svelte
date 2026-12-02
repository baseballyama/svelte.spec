<script>
	let a = $state(1);
	let b = $state(9);
	let s = $state('b');
	let f = $state(false);
	let xs = $state([3, 5]);
	let os = $state([{ id: 3, t: 'x y' }, { id: 5, t: 'a' }]);
	let o = $state({ id: 1, t: 'x y' });
	let tag = $state('div');
	const steps = [
		() => { a = 4; b = 4; f = true; xs = [7, 3, 8]; os = [{ id: 5, t: 'a' }, { id: 3, t: 'x y' }]; o = { id: 4, t: 'cd' }; tag = 'svg'; },
		() => { xs = [7]; o = null; },
		() => { b = 0; s = 'q'; os = [{ id: 5, t: 'a' }]; tag = 'b'; },
	];
	let step = 0;
</script>

<output>{#snippet row(p, q)}<span>{p}-{q}</span>{/snippet}<div>{@render row(a, s)}</div></output>
<button onclick={() => steps[step++]()}>next</button>
