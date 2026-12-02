<script>
	let a = $state(6);
	let b = $state(6);
	let s = $state('x y');
	let f = $state(true);
	let xs = $state([2, 6, 4, 1]);
	let os = $state([{ id: 2, t: 'b' }, { id: 3, t: 'q' }, { id: 5, t: 'b' }]);
	let o = $state({ id: 6, t: 'a' });
	let tag = $state('span');
	const steps = [
		() => { a = 2; xs = [6, 2, 4]; os = [{ id: 2, t: 'cd' }, { id: 1, t: 'cd' }]; },
		() => { a = 5; xs = [7, 6, 2, 4]; os = [{ id: 2, t: 'cd' }]; o = null; },
		() => { os = [{ id: 2, t: 'cd' }, { id: 9, t: 'n' }]; o = { id: 2, t: 'q' }; },
		() => { a = 7; b = 0; xs = [1, 6, 2]; os = [{ id: 9, t: 'a' }, { id: 2, t: 'a' }]; o = { id: 9, t: 'a' }; },
	];
	let step = 0;
</script>

<output><div>{@html a}</div></output>
<button onclick={() => steps[step++]()}>next</button>
