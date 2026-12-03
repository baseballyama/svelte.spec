<script>
	let a = $state(7);
	let b = $state(9);
	let s = $state('a');
	let f = $state(true);
	let xs = $state([5, 6, 1, 3, 2]);
	let os = $state([{ id: 6, t: 'b' }, { id: 1, t: 'a' }, { id: 4, t: 'x y' }]);
	let o = $state({ id: 8, t: 'q' });
	let tag = $state('b');
	const steps = [
		() => { a = 3; xs = [6, 7, 1, 5]; os = [{ id: 4, t: 'x y' }, { id: 6, t: 'b' }, { id: 9, t: 'n' }, { id: 1, t: 'cd' }]; },
		() => { a = 8; s = 'x y'; xs = [1, 5]; os = []; o = { id: 9, t: 'b' }; },
	];
	let step = 0;
</script>

<svelte:head><title>T {a}</title><title>U {s}</title><meta data-gen="x" name="g" content={'k'} /></svelte:head>
<output><i>{b * 2}</i></output>
<button onclick={() => steps[step++]()}>next</button>
