<script>
	let a = $state(6);
	let b = $state(7);
	let s = $state('q');
	let f = $state(true);
	let xs = $state([4, 6, 2, 1]);
	let os = $state([]);
	let o = $state({ id: 8, t: 'x y' });
	let tag = $state('div');
	const steps = [
		() => { a = 1; b = 1; s = 'cd'; xs = [4, 6, 7]; os = [{ id: 5, t: 'a' }, { id: 6, t: 'cd' }]; },
		() => { s = 'x y'; xs = [3, 6, 4]; os = [{ id: 5, t: 'x y' }, { id: 9, t: 'n' }]; o = { id: 6, t: 'cd' }; },
		() => { b = 4; xs = [6, 7, 3]; os = [{ id: 1, t: 'q' }, { id: 5, t: 'a' }, { id: 2, t: 'b' }]; o = { id: 1, t: 'x y' }; },
		() => { f = false; xs = [1, 2, 4, 5]; os = [{ id: 1, t: 'cd' }]; o = { id: 3, t: 'cd' }; },
	];
	let step = 0;
</script>

<output><div>{@html f ? null : s}</div></output>
<button onclick={() => steps[step++]()}>next</button>
