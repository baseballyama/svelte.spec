<script>
	let a = $state(1);
	let b = $state(2);
	let s = $state('x y');
	let f = $state(false);
	let xs = $state([1, 2]);
	let os = $state([{ id: 1, t: 'a' }, { id: 2, t: 'x y' }, { id: 5, t: 'q' }, { id: 3, t: 'cd' }]);
	let o = $state({ id: 5, t: 'cd' });
	let tag = $state('div');
	const steps = [
		() => { a = 8; s = 'a'; xs = [7, 1]; os = [{ id: 1, t: 'cd' }, { id: 9, t: 'n' }, { id: 2, t: 'x y' }, { id: 5, t: 'x y' }]; o = null; tag = 'b'; },
		() => { a = 0; s = 'x y'; xs = [3, 1, 6]; os = [{ id: 2, t: 'x y' }, { id: 9, t: 'n' }, { id: 1, t: 'b' }]; o = { id: 9, t: 'x y' }; },
	];
	let step = 0;
</script>

<svelte:head><title>T {a}</title><title>U {s}</title><meta data-gen="x" name="g" content={s} />{#if f}<meta data-gen="x" name="h" content="on" />{/if}</svelte:head>
<output>{a + 2 > 4 ? 'big' : 'small'}</output>
<button onclick={() => steps[step++]()}>next</button>
