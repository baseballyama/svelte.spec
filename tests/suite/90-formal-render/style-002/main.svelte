<script>
	let a = $state(0);
	let b = $state(9);
	let s = $state('a');
	let f = $state(false);
	let xs = $state([4, 3, 1]);
	let os = $state([{ id: 3, t: 'b' }, { id: 4, t: 'x y' }, { id: 2, t: 'cd' }, { id: 1, t: 'cd' }, { id: 6, t: 'q' }]);
	let o = $state(null);
	let tag = $state('span');
	const steps = [
		() => { s = 'b'; xs = [1, 3, 4]; os = [{ id: 1, t: 'cd' }, { id: 4, t: 'x y' }, { id: 3, t: 'q' }, { id: 2, t: 'cd' }]; tag = 'div'; },
		() => { a = 1; s = 'q'; os = [{ id: 1, t: 'q' }, { id: 9, t: 'n' }, { id: 4, t: 'x y' }]; o = { id: 3, t: 'a' }; tag = 'svg'; },
		() => { b = 3; s = 'b'; xs = [4, 7, 3, 1]; os = [{ id: 1, t: 'x y' }, { id: 9, t: 'n' }]; tag = 'div'; },
	];
	let step = 0;
</script>

<output><div style:color={f ? 'red' : null}>s</div></output>
<button onclick={() => steps[step++]()}>next</button>
