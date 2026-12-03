<script>
	let a = $state(4);
	let b = $state(1);
	let s = $state('q');
	let f = $state(false);
	let xs = $state([6, 1]);
	let os = $state([{ id: 4, t: 'cd' }, { id: 3, t: 'b' }, { id: 6, t: 'b' }, { id: 1, t: 'q' }, { id: 5, t: 'x y' }]);
	let o = $state({ id: 2, t: 'x y' });
	let tag = $state('span');
	const steps = [
		() => { b = 2; xs = [6, 7, 1]; os = [{ id: 9, t: 'n' }, { id: 3, t: 'b' }, { id: 4, t: 'cd' }]; },
		() => { a = 6; b = 0; xs = []; os = [{ id: 9, t: 'q' }]; o = { id: 7, t: 'x y' }; tag = null; },
		() => { b = 3; os = [{ id: 9, t: 'x y' }]; tag = 'svg'; },
	];
	let step = 0;
</script>

<svelte:head><meta data-gen="x" name="g" content={'z'} /></svelte:head>
<output>w{!f}</output>
<button onclick={() => steps[step++]()}>next</button>
