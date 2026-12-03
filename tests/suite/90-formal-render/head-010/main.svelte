<script>
	let a = $state(5);
	let b = $state(9);
	let s = $state('b');
	let f = $state(true);
	let xs = $state([1, 4, 5, 3, 2]);
	let os = $state([]);
	let o = $state({ id: 2, t: 'x y' });
	let tag = $state('div');
	const steps = [
		() => { a = 6; b = 8; o = { id: 4, t: 'a' }; },
		() => { s = 'a'; o = { id: 7, t: 'cd' }; tag = 'section'; },
	];
	let step = 0;
</script>

<svelte:head><meta data-gen="x" name="g" content={'m n'} /></svelte:head>
<output><span>{f}</span></output>
<button onclick={() => steps[step++]()}>next</button>
