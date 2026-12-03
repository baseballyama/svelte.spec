<script>
	let a = $state(8);
	let b = $state(1);
	let s = $state('cd');
	let f = $state(true);
	let xs = $state([5, 2, 1, 4, 6]);
	let os = $state([{ id: 3, t: 'b' }, { id: 4, t: 'q' }]);
	let o = $state({ id: 1, t: 'a' });
	let tag = $state('svg');
	const steps = [
		() => { b = 4; xs = [6, 1, 3, 2, 4]; os = [{ id: 9, t: 'n' }, { id: 4, t: 'a' }, { id: 3, t: 'q' }]; o = null; tag = 'b'; },
		() => { a = 7; b = 9; s = 'x y'; xs = [4, 2, 1, 3]; os = [{ id: 4, t: 'a' }, { id: 9, t: 'n' }]; },
		() => { a = 9; xs = [2, 5, 1, 4, 3]; os = [{ id: 4, t: 'a' }]; o = { id: 8, t: 'cd' }; },
		() => { b = 0; o = { id: 1, t: 'b' }; },
	];
	let step = 0;
</script>

<svelte:head><title>T {a % 3}</title><meta data-gen="x" name="g" content={s} /></svelte:head>
<output>{f}</output>
<button onclick={() => steps[step++]()}>next</button>
