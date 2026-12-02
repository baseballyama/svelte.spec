<script>
	let a = $state(0);
	let b = $state(0);
	let s = $state('a');
	let f = $state(true);
	let xs = $state([2, 4, 5, 1]);
	let os = $state([{ id: 4, t: 'cd' }, { id: 3, t: 'a' }, { id: 1, t: 'cd' }, { id: 6, t: 'q' }]);
	let o = $state({ id: 3, t: 'a' });
	let tag = $state('b');
	const steps = [
		() => { a = 2; b = 2; xs = [7, 4, 2, 8]; os = [{ id: 4, t: 'q' }, { id: 3, t: 'a' }]; o = { id: 8, t: 'cd' }; },
		() => { xs = [7, 8, 4]; },
		() => { a = 4; s = 'b'; f = false; xs = [8, 7]; },
	];
	let step = 0;
</script>

<output><div>{#key f}<i>{b}</i>{/key}</div></output>
<button onclick={() => steps[step++]()}>next</button>
