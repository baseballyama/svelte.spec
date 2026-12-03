<script>
	let a = $state(8);
	let b = $state(9);
	let s = $state('a');
	let f = $state(false);
	let xs = $state([2, 6]);
	let os = $state([]);
	let o = $state({ id: 1, t: 'cd' });
	let tag = $state('b');
	const steps = [
		() => { a = 3; b = 7; s = 'q'; f = true; xs = [7, 2, 8]; o = null; tag = 'div'; },
		() => { a = 1; f = false; o = { id: 1, t: 'b' }; tag = 'b'; },
	];
	let step = 0;
</script>

<svelte:head><meta data-gen="x" name="g" content={'m n'} /></svelte:head>
<output><div data-v={a % 3 % 2 === 0}><div><b>{b + 1}</b></div></div></output>
<button onclick={() => steps[step++]()}>next</button>
