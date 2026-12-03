<script>
	let a = $state(5);
	let b = $state(2);
	let s = $state('a');
	let f = $state(false);
	let xs = $state([5, 4]);
	let os = $state([{ id: 1, t: 'b' }, { id: 3, t: 'x y' }, { id: 2, t: 'b' }, { id: 6, t: 'cd' }]);
	let o = $state({ id: 5, t: 'q' });
	let tag = $state('svg');
	const steps = [
		() => { a = 4; xs = [1, 4, 2, 6, 5]; os = [{ id: 1, t: 'b' }, { id: 3, t: 'x y' }]; o = { id: 9, t: 'q' }; },
		() => { s = 'cd'; f = true; os = [{ id: 1, t: 'b' }]; tag = 'span'; },
		() => { a = 5; s = 'a'; xs = [4, 2, 7, 1]; os = [{ id: 1, t: 'cd' }, { id: 9, t: 'n' }]; o = { id: 9, t: 'cd' }; },
	];
	let step = 0;
</script>

<svelte:head><title>T {'k'}</title><meta data-gen="x" name="g" content={s + '!'} />{#if f}<meta data-gen="x" name="h" content="on" />{/if}</svelte:head>
<output>x{xs.length}</output>
<button onclick={() => steps[step++]()}>next</button>
