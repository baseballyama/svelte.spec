<script>
	let a = $state(5);
	let b = $state(1);
	let s = $state('a');
	let f = $state(false);
	let xs = $state([4, 6]);
	let os = $state([{ id: 3, t: 'a' }]);
	let o = $state({ id: 6, t: 'a' });
	let tag = $state('div');
	const steps = [
		() => { b = 7; xs = [1, 3, 5]; o = { id: 1, t: 'q' }; tag = 'b'; },
		() => { a = 2; b = 3; f = true; xs = [7, 1]; tag = 'div'; },
		() => { a = 7; b = 7; s = 'b'; xs = [1, 7]; o = { id: 9, t: 'b' }; tag = 'span'; },
	];
	let step = 0;
</script>

<svelte:head><meta data-gen="x" name="g" content={s + '!'} /></svelte:head>
<output><b>{xs.length}</b></output>
<button onclick={() => steps[step++]()}>next</button>
