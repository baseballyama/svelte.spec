<script>
	let a = $state(5);
	let b = $state(0);
	let s = $state('q');
	let f = $state(false);
	let xs = $state([1, 5, 4, 3]);
	let os = $state([{ id: 2, t: 'a' }, { id: 5, t: 'cd' }, { id: 4, t: 'q' }, { id: 1, t: 'x y' }]);
	let o = $state({ id: 9, t: 'cd' });
	let tag = $state(null);
	const steps = [
		() => { s = 'cd'; f = true; xs = [1, 3, 5, 6, 2]; os = [{ id: 5, t: 'b' }, { id: 3, t: 'x y' }]; o = { id: 7, t: 'x y' }; tag = 'section'; },
		() => { xs = [6, 5, 1, 3, 7]; os = [{ id: 5, t: 'b' }]; },
		() => { a = 8; xs = [1, 7, 6, 5, 3]; tag = 'b'; },
		() => { b = 4; xs = [6, 7, 1, 5]; os = [{ id: 5, t: 'b' }, { id: 9, t: 'n' }]; },
	];
	let step = 0;
</script>

<output><div style="color: blue; display: block" style:color={f ? 'red' : null}>s</div></output>
<button onclick={() => steps[step++]()}>next</button>
