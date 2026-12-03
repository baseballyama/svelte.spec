<script>
	let a = $state(0);
	let b = $state(7);
	let s = $state('b');
	let f = $state(false);
	let xs = $state([2, 4, 3, 5]);
	let os = $state([{ id: 1, t: 'b' }]);
	let o = $state({ id: 2, t: 'b' });
	let tag = $state('section');
	const steps = [
		() => { a = 5; s = 'a'; f = true; xs = [3, 2, 4]; os = [{ id: 5, t: 'cd' }, { id: 6, t: 'cd' }, { id: 3, t: 'x y' }]; o = { id: 9, t: 'x y' }; tag = 'span'; },
		() => { b = 1; f = false; xs = [3, 7]; o = { id: 4, t: 'q' }; tag = 'div'; },
	];
	let step = 0;
</script>

<svelte:head><meta data-gen="x" name="g" content={s + '!'} /></svelte:head>
<output><em>e</em>{f}</output>
<button onclick={() => steps[step++]()}>next</button>
