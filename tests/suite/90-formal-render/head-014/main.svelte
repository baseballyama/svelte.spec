<script>
	let a = $state(2);
	let b = $state(4);
	let s = $state('a');
	let f = $state(false);
	let xs = $state([3, 4]);
	let os = $state([{ id: 5, t: 'q' }, { id: 2, t: 'a' }, { id: 6, t: 'b' }, { id: 3, t: 'q' }, { id: 1, t: 'a' }]);
	let o = $state(null);
	let tag = $state('b');
	const steps = [
		() => { b = 0; s = 'x y'; xs = [4, 7, 3]; os = [{ id: 6, t: 'b' }, { id: 5, t: 'cd' }, { id: 2, t: 'x y' }, { id: 3, t: 'q' }]; },
		() => { a = 8; b = 7; xs = [4, 8, 7]; o = { id: 5, t: 'cd' }; tag = null; },
	];
	let step = 0;
</script>

<svelte:head><meta data-gen="x" name="g" content={xs.length > 4 ? 'big' : 'small'} /></svelte:head>
<output><div>{b + 3}</div></output>
<button onclick={() => steps[step++]()}>next</button>
