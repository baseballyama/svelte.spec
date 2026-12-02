<script>
	let a = $state(0);
	let b = $state(3);
	let s = $state('b');
	let f = $state(true);
	let xs = $state([6, 3, 5, 4]);
	let os = $state([{ id: 1, t: 'q' }, { id: 2, t: 'b' }]);
	let o = $state(null);
	let tag = $state('section');
	const steps = [
		() => { a = 8; xs = [7, 8, 6]; os = [{ id: 9, t: 'n' }, { id: 1, t: 'x y' }, { id: 2, t: 'b' }]; o = { id: 8, t: 'cd' }; tag = 'b'; },
		() => { b = 2; s = 'cd'; xs = [4, 3, 1, 5, 2]; os = [{ id: 9, t: 'a' }]; o = { id: 6, t: 'a' }; },
	];
	let step = 0;
</script>

<output><div style={f ? 'display: none' : null} style:color={f ? 'red' : null}>s</div></output>
<button onclick={() => steps[step++]()}>next</button>
