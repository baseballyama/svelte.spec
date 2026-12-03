<script>
	let a = $state(7);
	let b = $state(6);
	let s = $state('b');
	let f = $state(true);
	let xs = $state([5]);
	let os = $state([{ id: 5, t: 'b' }, { id: 1, t: 'b' }]);
	let o = $state(null);
	let tag = $state('div');
	const steps = [
		() => { b = 3; xs = [4]; os = [{ id: 9, t: 'n' }, { id: 5, t: 'b' }, { id: 1, t: 'a' }]; },
		() => { a = 5; b = 8; s = 'cd'; os = [{ id: 5, t: 'b' }, { id: 9, t: 'n' }]; tag = 'svg'; },
	];
	let step = 0;
</script>

<svelte:head><title>T {s}</title><meta data-gen="x" name="g" content={'m n'} /></svelte:head>
<output><span>{f}</span></output>
<button onclick={() => steps[step++]()}>next</button>
