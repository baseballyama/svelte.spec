<script>
	let a = $state(8);
	let b = $state(2);
	let s = $state('a');
	let f = $state(false);
	let xs = $state([4, 6, 5]);
	let os = $state([{ id: 3, t: 'b' }, { id: 2, t: 'q' }]);
	let o = $state(null);
	let tag = $state('svg');
	const steps = [
		() => { a = 9; b = 0; s = 'x y'; f = true; xs = []; },
		() => { xs = [2]; os = [{ id: 9, t: 'n' }, { id: 2, t: 'q' }, { id: 3, t: 'b' }]; o = { id: 2, t: 'b' }; },
		() => { a = 7; b = 6; s = 'b'; xs = [2, 7]; },
	];
	let step = 0;
</script>

<svelte:head><title>T {a}</title><title>U {s}</title><meta data-gen="x" name="g" content={a * 2 > 4 ? 'big' : 'small'} />{#if f}<meta data-gen="x" name="h" content="on" />{/if}</svelte:head>
<output><div>{xs.length % 2 === 0}</div></output>
<button onclick={() => steps[step++]()}>next</button>
