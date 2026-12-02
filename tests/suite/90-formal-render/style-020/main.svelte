<script>
	let a = $state(5);
	let b = $state(4);
	let s = $state('cd');
	let f = $state(true);
	let xs = $state([4, 2, 1, 3]);
	let os = $state([{ id: 3, t: 'x y' }, { id: 2, t: 'x y' }, { id: 6, t: 'q' }, { id: 1, t: 'q' }]);
	let o = $state({ id: 5, t: 'a' });
	let tag = $state('section');
	const steps = [
		() => { b = 1; f = false; xs = [1]; os = [{ id: 2, t: 'a' }]; o = { id: 7, t: 'x y' }; },
		() => { a = 4; b = 8; os = [{ id: 2, t: 'x y' }]; o = null; tag = 'svg'; },
		() => { f = true; xs = [1, 7]; os = [{ id: 2, t: 'x y' }, { id: 9, t: 'n' }]; o = { id: 9, t: 'q' }; tag = 'section'; },
	];
	let step = 0;
</script>

<output><div style:color|important={f ? 'red' : null} style:background-color={a > 4 ? 'green' : 'yellow'}>s</div></output>
<button onclick={() => steps[step++]()}>next</button>
