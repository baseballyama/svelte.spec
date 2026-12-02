<script>
	let a = $state(5);
	let b = $state(8);
	let s = $state('x y');
	let f = $state(true);
	let xs = $state([5, 1, 6, 2]);
	let os = $state([{ id: 4, t: 'q' }, { id: 5, t: 'q' }, { id: 1, t: 'a' }]);
	let o = $state({ id: 5, t: 'q' });
	let tag = $state('section');
	const steps = [
		() => { b = 2; xs = [2, 1, 5, 7, 6]; os = [{ id: 1, t: 'a' }, { id: 4, t: 'b' }, { id: 9, t: 'n' }, { id: 5, t: 'q' }]; },
		() => { s = 'cd'; f = false; xs = [2]; os = [{ id: 9, t: 'n' }, { id: 1, t: 'a' }]; },
		() => { a = 9; b = 6; o = { id: 9, t: 'b' }; },
	];
	let step = 0;
</script>

<output><div style={f ? 'display: none' : null} style:color={f ? 'red' : null} style:background-color={a > 4 ? 'green' : 'yellow'}>s</div></output>
<button onclick={() => steps[step++]()}>next</button>
