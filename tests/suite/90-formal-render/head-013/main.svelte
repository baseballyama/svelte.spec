<script>
	let a = $state(6);
	let b = $state(2);
	let s = $state('q');
	let f = $state(false);
	let xs = $state([1]);
	let os = $state([]);
	let o = $state({ id: 8, t: 'q' });
	let tag = $state('div');
	const steps = [
		() => { a = 8; b = 1; f = true; xs = [1, 7]; os = [{ id: 2, t: 'b' }, { id: 6, t: 'b' }]; },
		() => { a = 0; b = 0; xs = [7, 1]; os = [{ id: 2, t: 'x y' }, { id: 9, t: 'n' }, { id: 6, t: 'b' }]; o = { id: 2, t: 'cd' }; },
		() => { a = 9; b = 4; s = 'x y'; xs = [1, 7]; tag = null; },
		() => { a = 1; b = 2; f = false; xs = [6, 4]; os = [{ id: 9, t: 'x y' }, { id: 2, t: 'cd' }]; tag = 'span'; },
	];
	let step = 0;
</script>

<svelte:head><title>T {a}</title><title>U {s}</title><meta data-gen="x" name="g" content={s + '!'} /></svelte:head>
<output><em>e</em>{xs.length > 4 ? 'big' : 'small'}</output>
<button onclick={() => steps[step++]()}>next</button>
