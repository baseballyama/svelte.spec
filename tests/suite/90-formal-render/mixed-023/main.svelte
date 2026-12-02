<script>
	let a = $state(0);
	let b = $state(5);
	let s = $state('q');
	let f = $state(false);
	let xs = $state([6]);
	let os = $state([{ id: 6, t: 'a' }, { id: 5, t: 'x y' }, { id: 4, t: 'q' }, { id: 3, t: 'x y' }, { id: 1, t: 'x y' }]);
	let o = $state(null);
	let tag = $state('b');
	const steps = [
		() => { a = 9; b = 3; s = 'cd'; xs = [8, 6, 7]; os = [{ id: 3, t: 'b' }, { id: 6, t: 'a' }, { id: 1, t: 'a' }, { id: 5, t: 'b' }, { id: 4, t: 'q' }]; tag = null; },
		() => { a = 6; f = true; os = [{ id: 1, t: 'a' }, { id: 6, t: 'a' }, { id: 5, t: 'a' }, { id: 4, t: 'b' }, { id: 3, t: 'b' }]; o = { id: 2, t: 'x y' }; },
		() => { a = 1; xs = [8]; os = [{ id: 3, t: 'q' }, { id: 1, t: 'x y' }, { id: 6, t: 'cd' }, { id: 2, t: 'a' }, { id: 4, t: 'cd' }]; },
	];
	let step = 0;
</script>

<output><div>{a > 4}{b}</div></output>
<button onclick={() => steps[step++]()}>next</button>
