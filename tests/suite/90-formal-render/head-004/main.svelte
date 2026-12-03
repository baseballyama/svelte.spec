<script>
	let a = $state(9);
	let b = $state(7);
	let s = $state('a');
	let f = $state(true);
	let xs = $state([4, 1, 6]);
	let os = $state([{ id: 5, t: 'b' }, { id: 1, t: 'b' }, { id: 2, t: 'a' }]);
	let o = $state({ id: 2, t: 'x y' });
	let tag = $state('svg');
	const steps = [
		() => { a = 4; xs = [4, 1, 6, 5, 2]; os = [{ id: 1, t: 'q' }, { id: 9, t: 'n' }, { id: 2, t: 'cd' }, { id: 5, t: 'b' }]; o = { id: 4, t: 'b' }; },
		() => { a = 1; s = 'x y'; xs = [7, 4, 8, 5, 6, 1]; os = [{ id: 5, t: 'cd' }, { id: 1, t: 'cd' }, { id: 4, t: 'x y' }, { id: 3, t: 'q' }, { id: 6, t: 'a' }]; tag = 'span'; },
	];
	let step = 0;
</script>

<svelte:head><title>T {b + 3}</title><meta data-gen="x" name="g" content={xs.length > 4 ? 'big' : 'small'} />{#if f}<meta data-gen="x" name="h" content="on" />{/if}</svelte:head>
<output><b>{a % 3 % 2 === 0}</b></output>
<button onclick={() => steps[step++]()}>next</button>
