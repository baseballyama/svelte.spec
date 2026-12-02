<script>
	let a = $state(9);
	let b = $state(7);
	let s = $state('a');
	let f = $state(false);
	let xs = $state([6, 4, 2, 1]);
	let os = $state([{ id: 2, t: 'a' }]);
	let o = $state({ id: 5, t: 'q' });
	let tag = $state('div');
	const steps = [
		() => { a = 3; s = 'b'; xs = [7, 6]; os = [{ id: 2, t: 'a' }, { id: 6, t: 'x y' }, { id: 1, t: 'a' }, { id: 4, t: 'cd' }]; tag = 'span'; },
		() => { a = 8; b = 6; f = true; xs = [6, 7, 8]; os = [{ id: 2, t: 'cd' }]; o = { id: 2, t: 'b' }; tag = 'div'; },
	];
	let step = 0;
</script>

<output><div>{@html s}</div></output>
<button onclick={() => steps[step++]()}>next</button>
