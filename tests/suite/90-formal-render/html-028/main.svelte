<script>
	let a = $state(5);
	let b = $state(7);
	let s = $state('a');
	let f = $state(true);
	let xs = $state([2, 1, 6]);
	let os = $state([]);
	let o = $state(null);
	let tag = $state('div');
	const steps = [
		() => { f = false; xs = [2, 7]; os = [{ id: 5, t: 'x y' }, { id: 3, t: 'a' }, { id: 1, t: 'x y' }, { id: 6, t: 'a' }, { id: 4, t: 'x y' }]; o = { id: 7, t: 'a' }; },
		() => { a = 4; b = 9; s = 'b'; f = true; xs = [2, 5, 3, 6]; os = [{ id: 3, t: 'a' }, { id: 4, t: 'a' }]; o = { id: 8, t: 'q' }; tag = null; },
		() => { b = 0; xs = [8, 2, 7]; },
	];
	let step = 0;
</script>

<output><div>{@html f ? null : s}</div></output>
<button onclick={() => steps[step++]()}>next</button>
