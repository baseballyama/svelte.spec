<script>
	let a = $state(4);
	let b = $state(6);
	let s = $state('x y');
	let f = $state(false);
	let xs = $state([4, 5, 2, 6, 1]);
	let os = $state([{ id: 3, t: 'b' }, { id: 2, t: 'x y' }, { id: 4, t: 'q' }, { id: 5, t: 'q' }, { id: 6, t: 'x y' }]);
	let o = $state({ id: 3, t: 'b' });
	let tag = $state('div');
	const steps = [
		() => { b = 1; s = 'a'; xs = [6, 2, 1, 4, 7, 5, 8]; os = [{ id: 4, t: 'x y' }, { id: 5, t: 'x y' }, { id: 3, t: 'b' }, { id: 6, t: 'q' }, { id: 1, t: 'q' }]; o = { id: 7, t: 'x y' }; tag = null; },
		() => { a = 9; b = 0; s = 'q'; xs = [6, 8, 7, 1, 2]; os = [{ id: 6, t: 'q' }, { id: 3, t: 'q' }, { id: 4, t: 'x y' }, { id: 5, t: 'x y' }]; o = { id: 3, t: 'b' }; },
		() => { s = 'cd'; f = true; xs = [1, 4, 5]; os = [{ id: 4, t: 'a' }, { id: 3, t: 'q' }, { id: 6, t: 'a' }, { id: 1, t: 'b' }, { id: 2, t: 'b' }]; o = null; },
	];
	let step = 0;
</script>

<output><div style={f ? 'display: none' : null} style:color={f ? 'red' : null}>s</div></output>
<button onclick={() => steps[step++]()}>next</button>
