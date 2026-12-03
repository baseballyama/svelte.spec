<script>
	let a = $state(1);
	let b = $state(4);
	let s = $state('b');
	let f = $state(true);
	let xs = $state([]);
	let os = $state([{ id: 2, t: 'cd' }, { id: 4, t: 'b' }, { id: 6, t: 'a' }, { id: 3, t: 'cd' }, { id: 5, t: 'x y' }]);
	let o = $state({ id: 3, t: 'q' });
	let tag = $state('section');
	const steps = [
		() => { a = 5; s = 'cd'; xs = [3, 6, 4]; os = [{ id: 2, t: 'x y' }, { id: 6, t: 'x y' }, { id: 4, t: 'b' }]; o = { id: 6, t: 'x y' }; },
		() => { a = 1; xs = [4, 6, 3, 8, 7]; os = [{ id: 2, t: 'x y' }, { id: 9, t: 'n' }]; },
		() => { a = 8; b = 8; os = [{ id: 9, t: 'n' }, { id: 2, t: 'a' }]; o = { id: 5, t: 'cd' }; tag = 'svg'; },
	];
	let step = 0;
</script>

<svelte:head><title>T {!f}</title><meta data-gen="x" name="g" content={s + '!'} />{#if f}<meta data-gen="x" name="h" content="on" />{/if}</svelte:head>
<output><em>e</em>{b * 2 > 4 ? 'big' : 'small'}</output>
<button onclick={() => steps[step++]()}>next</button>
