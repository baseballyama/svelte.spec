<script>
	let a = $state(0);
	let b = $state(2);
	let s = $state('b');
	let f = $state(false);
	let xs = $state([]);
	let os = $state([{ id: 5, t: 'b' }, { id: 3, t: 'q' }, { id: 6, t: 'q' }, { id: 2, t: 'q' }]);
	let o = $state(null);
	let tag = $state('b');
	const steps = [
		() => { b = 4; s = 'x y'; xs = [1, 4, 3]; os = [{ id: 5, t: 'b' }, { id: 3, t: 'q' }]; },
		() => { a = 4; s = 'q'; os = [{ id: 9, t: 'n' }, { id: 5, t: 'x y' }]; o = { id: 8, t: 'cd' }; },
	];
	let step = 0;
</script>

<svelte:head><title>T {a}</title><title>U {s}</title><meta data-gen="x" name="g" content={a > 4 ? 'big' : 'small'} />{#if f}<meta data-gen="x" name="h" content="on" />{/if}</svelte:head>
<output><em>e</em>{b + 2}</output>
<button onclick={() => steps[step++]()}>next</button>
