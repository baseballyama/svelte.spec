<script>
	let a = $state(0);
	let b = $state(3);
	let s = $state('b');
	let f = $state(false);
	let xs = $state([2, 3, 5]);
	let os = $state([{ id: 6, t: 'cd' }, { id: 2, t: 'cd' }]);
	let o = $state({ id: 3, t: 'b' });
	let tag = $state('span');
	const steps = [
		() => { a = 2; xs = [8, 7, 2]; os = [{ id: 2, t: 'q' }, { id: 6, t: 'b' }]; o = { id: 5, t: 'a' }; },
		() => { a = 5; xs = [1, 2, 5]; o = { id: 6, t: 'a' }; },
		() => { b = 0; xs = [5, 4, 6]; os = [{ id: 9, t: 'n' }, { id: 2, t: 'q' }, { id: 6, t: 'a' }]; o = { id: 8, t: 'q' }; tag = 'b'; },
		() => { a = 0; s = 'q'; f = true; xs = [6, 4, 5]; os = [{ id: 2, t: 'q' }, { id: 6, t: 'a' }, { id: 9, t: 'b' }]; },
	];
	let step = 0;
</script>

<svelte:head><title>T {a}</title><title>U {s}</title><meta data-gen="x" name="g" content={b > 4 ? 'big' : 'small'} /></svelte:head>
<output>x{b % 2 === 0}</output>
<button onclick={() => steps[step++]()}>next</button>
