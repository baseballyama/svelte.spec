<script>
	let a = $state(6);
	let b = $state(9);
	let s = $state('q');
	let f = $state(false);
	let xs = $state([4]);
	let os = $state([{ id: 3, t: 'q' }, { id: 6, t: 'q' }, { id: 2, t: 'q' }, { id: 5, t: 'x y' }]);
	let o = $state(null);
	let tag = $state('div');
	const steps = [
		() => { a = 0; os = [{ id: 9, t: 'n' }, { id: 6, t: 'cd' }, { id: 3, t: 'x y' }]; o = { id: 1, t: 'b' }; },
		() => { b = 8; xs = [7, 4]; os = [{ id: 9, t: 'x y' }, { id: 6, t: 'cd' }]; tag = 'section'; },
		() => { a = 7; xs = [7, 8]; os = [{ id: 9, t: 'x y' }]; },
	];
	let step = 0;
</script>

<output><div>{@html a}</div></output>
<button onclick={() => steps[step++]()}>next</button>
