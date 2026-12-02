<script>
	let a = $state(8);
	let b = $state(8);
	let s = $state('q');
	let f = $state(true);
	let xs = $state([5, 4, 6, 1, 2]);
	let os = $state([{ id: 1, t: 'cd' }, { id: 3, t: 'x y' }]);
	let o = $state({ id: 9, t: 'b' });
	let tag = $state('svg');
	const steps = [
		() => { xs = [5, 1, 6, 4]; os = [{ id: 4, t: 'b' }, { id: 2, t: 'cd' }, { id: 5, t: 'x y' }]; o = { id: 9, t: 'a' }; },
		() => { a = 7; xs = [7, 1, 8, 6, 5]; os = [{ id: 9, t: 'n' }, { id: 4, t: 'b' }]; },
	];
	let step = 0;
</script>

<output><span class:z={xs.length > 6}>{a}</span></output>
<button onclick={() => steps[step++]()}>next</button>
