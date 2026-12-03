<script>
	let a = $state(1);
	let b = $state(3);
	let s = $state('cd');
	let f = $state(true);
	let xs = $state([5, 3, 2, 1, 4]);
	let os = $state([{ id: 4, t: 'q' }, { id: 3, t: 'b' }, { id: 6, t: 'cd' }, { id: 1, t: 'cd' }]);
	let o = $state({ id: 8, t: 'a' });
	let tag = $state('div');
	const steps = [
		() => { xs = [5, 3, 1, 2]; os = [{ id: 4, t: 'q' }, { id: 9, t: 'n' }, { id: 6, t: 'b' }, { id: 3, t: 'a' }]; o = { id: 7, t: 'x y' }; tag = 'svg'; },
		() => { xs = [5, 8, 7]; os = [{ id: 6, t: 'cd' }]; o = { id: 2, t: 'b' }; tag = null; },
	];
	let step = 0;
</script>

<svelte:head><title>T {a + 2 > 4}</title><meta data-gen="x" name="g" content={'m n'} />{#if f}<meta data-gen="x" name="h" content="on" />{/if}</svelte:head>
<output><em>e</em>{s}</output>
<button onclick={() => steps[step++]()}>next</button>
