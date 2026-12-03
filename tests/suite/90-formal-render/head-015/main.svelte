<script>
	let a = $state(0);
	let b = $state(7);
	let s = $state('q');
	let f = $state(false);
	let xs = $state([5, 4, 6, 2]);
	let os = $state([]);
	let o = $state(null);
	let tag = $state(null);
	const steps = [
		() => { a = 3; b = 5; os = [{ id: 2, t: 'a' }, { id: 6, t: 'cd' }, { id: 3, t: 'cd' }]; o = { id: 9, t: 'cd' }; tag = 'b'; },
		() => { b = 2; os = [{ id: 3, t: 'cd' }, { id: 2, t: 'b' }, { id: 9, t: 'n' }, { id: 6, t: 'q' }]; },
		() => { a = 4; s = 'cd'; xs = [6, 5, 3, 1, 2]; os = [{ id: 6, t: 'b' }, { id: 2, t: 'b' }, { id: 9, t: 'n' }, { id: 3, t: 'cd' }]; o = { id: 1, t: 'x y' }; },
	];
	let step = 0;
</script>

<svelte:head><title>T {a}</title><title>U {s}</title><meta data-gen="x" name="g" content={b > 4 ? 'big' : 'small'} />{#if f}<meta data-gen="x" name="h" content="on" />{/if}</svelte:head>
<output><em>e</em>{b % 3 > 4 ? 'big' : 'small'}</output>
<button onclick={() => steps[step++]()}>next</button>
