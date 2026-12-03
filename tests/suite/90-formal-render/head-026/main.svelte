<script>
	let a = $state(5);
	let b = $state(3);
	let s = $state('q');
	let f = $state(false);
	let xs = $state([4, 2, 3, 5]);
	let os = $state([{ id: 2, t: 'cd' }, { id: 5, t: 'cd' }]);
	let o = $state({ id: 2, t: 'a' });
	let tag = $state('span');
	const steps = [
		() => { b = 1; xs = [8, 7, 4]; tag = 'section'; },
		() => { a = 4; b = 3; xs = [1, 2, 4]; os = [{ id: 5, t: 'cd' }]; o = { id: 1, t: 'b' }; },
	];
	let step = 0;
</script>

<svelte:head><title>T {'k'}</title><meta data-gen="x" name="g" content={s} />{#if f}<meta data-gen="x" name="h" content="on" />{/if}</svelte:head>
<output>{f}</output>
<button onclick={() => steps[step++]()}>next</button>
