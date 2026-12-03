<script>
	let a = $state(4);
	let b = $state(9);
	let s = $state('a');
	let f = $state(true);
	let xs = $state([1, 4]);
	let os = $state([{ id: 5, t: 'a' }]);
	let o = $state({ id: 6, t: 'a' });
	let tag = $state('div');
	const steps = [
		() => { a = 6; b = 5; s = 'q'; xs = [7, 1]; os = [{ id: 6, t: 'x y' }, { id: 4, t: 'a' }]; },
		() => { a = 1; b = 6; xs = [1, 7]; os = [{ id: 1, t: 'x y' }, { id: 4, t: 'a' }]; tag = null; },
		() => { b = 5; f = false; xs = [7, 1]; os = [{ id: 4, t: 'a' }, { id: 1, t: 'a' }, { id: 9, t: 'n' }]; tag = 'svg'; },
		() => { a = 2; s = 'a'; xs = [7]; },
	];
	let step = 0;
</script>

<svelte:head><title>T {a + 3}</title><meta data-gen="x" name="g" content={s} /></svelte:head>
<output><div data-v={b % 2 === 0}>y z{s + '!'}</div></output>
<button onclick={() => steps[step++]()}>next</button>
