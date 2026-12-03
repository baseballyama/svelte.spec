<script>
	let a = $state(9);
	let b = $state(3);
	let s = $state('q');
	let f = $state(false);
	let xs = $state([]);
	let os = $state([{ id: 1, t: 'a' }, { id: 3, t: 'a' }, { id: 4, t: 'b' }, { id: 6, t: 'a' }, { id: 5, t: 'x y' }]);
	let o = $state({ id: 9, t: 'q' });
	let tag = $state('svg');
	const steps = [
		() => { s = 'a'; os = [{ id: 1, t: 'a' }, { id: 3, t: 'x y' }, { id: 9, t: 'n' }]; o = null; },
		() => { a = 2; tag = 'span'; },
		() => { b = 5; s = 'cd'; os = [{ id: 1, t: 'a' }]; },
	];
	let step = 0;
</script>

<svelte:head><title>T {a}</title><title>U {s}</title><meta data-gen="x" name="g" content={s + '!'} /></svelte:head>
<output><span>{f}</span></output>
<button onclick={() => steps[step++]()}>next</button>
