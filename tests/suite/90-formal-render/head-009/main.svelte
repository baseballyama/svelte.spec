<script>
	let a = $state(1);
	let b = $state(1);
	let s = $state('b');
	let f = $state(false);
	let xs = $state([1, 4, 3]);
	let os = $state([{ id: 2, t: 'a' }, { id: 6, t: 'b' }]);
	let o = $state({ id: 2, t: 'cd' });
	let tag = $state('div');
	const steps = [
		() => { s = 'a'; xs = [1, 7, 8]; os = [{ id: 2, t: 'a' }, { id: 6, t: 'q' }]; tag = 'b'; },
		() => { a = 4; s = 'q'; xs = [8, 1, 7]; os = [{ id: 4, t: 'x y' }, { id: 3, t: 'x y' }]; tag = 'span'; },
		() => { b = 2; s = 'a'; xs = [1, 8]; tag = null; },
		() => { a = 8; s = 'x y'; f = true; xs = [6, 4, 5]; os = [{ id: 3, t: 'x y' }, { id: 9, t: 'n' }, { id: 4, t: 'x y' }]; },
	];
	let step = 0;
</script>

<svelte:head><title>T {b * 2}</title><meta data-gen="x" name="g" content={s} /></svelte:head>
<output><em>e</em>{a + 1 % 2 === 0}</output>
<button onclick={() => steps[step++]()}>next</button>
