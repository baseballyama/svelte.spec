<script>
	let a = $state(4);
	let b = $state(6);
	let s = $state('q');
	let f = $state(false);
	let xs = $state([2, 5, 6]);
	let os = $state([{ id: 3, t: 'q' }, { id: 6, t: 'q' }, { id: 4, t: 'b' }]);
	let o = $state({ id: 5, t: 'a' });
	let tag = $state('div');
	const steps = [
		() => { a = 8; b = 4; s = 'a'; f = true; os = [{ id: 9, t: 'n' }, { id: 4, t: 'b' }, { id: 3, t: 'q' }, { id: 6, t: 'q' }]; o = null; tag = null; },
		() => { a = 6; b = 2; xs = [5, 8, 7, 6, 2]; os = [{ id: 4, t: 'b' }, { id: 9, t: 'x y' }]; o = { id: 2, t: 'a' }; tag = 'svg'; },
		() => { f = false; xs = [8, 5, 7]; os = [{ id: 4, t: 'a' }, { id: 9, t: 'b' }]; },
	];
	let step = 0;
</script>

<svelte:head><title>T {a}</title><title>U {s}</title><meta data-gen="x" name="g" content={s} />{#if f}<meta data-gen="x" name="h" content="on" />{/if}</svelte:head>
<output>y z{xs.length > 3}</output>
<button onclick={() => steps[step++]()}>next</button>
