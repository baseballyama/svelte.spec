<script>
	let a = $state(0);
	let b = $state(8);
	let s = $state('q');
	let f = $state(true);
	let xs = $state([1, 5, 4]);
	let os = $state([{ id: 5, t: 'a' }, { id: 6, t: 'b' }, { id: 3, t: 'b' }, { id: 1, t: 'a' }]);
	let o = $state({ id: 5, t: 'b' });
	let tag = $state('div');
	const steps = [
		() => { a = 1; xs = [5, 1, 4]; o = { id: 7, t: 'cd' }; tag = null; },
		() => { a = 9; b = 3; xs = [7, 1, 5]; os = [{ id: 5, t: 'x y' }, { id: 2, t: 'a' }]; o = { id: 6, t: 'b' }; tag = 'div'; },
		() => { b = 6; s = 'a'; f = false; os = [{ id: 2, t: 'a' }, { id: 5, t: 'a' }]; o = { id: 8, t: 'a' }; },
		() => { a = 2; b = 7; s = 'b'; f = true; xs = [7, 8]; os = [{ id: 9, t: 'n' }, { id: 2, t: 'q' }]; o = { id: 7, t: 'x y' }; },
	];
	let step = 0;
</script>

<svelte:head><title>T {s}</title><meta data-gen="x" name="g" content={'k'} /></svelte:head>
<output>{b + 3}</output>
<button onclick={() => steps[step++]()}>next</button>
