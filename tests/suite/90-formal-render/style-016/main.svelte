<script>
	let a = $state(3);
	let b = $state(8);
	let s = $state('b');
	let f = $state(false);
	let xs = $state([1, 6, 5]);
	let os = $state([{ id: 1, t: 'cd' }, { id: 3, t: 'cd' }, { id: 6, t: 'cd' }]);
	let o = $state({ id: 4, t: 'a' });
	let tag = $state('section');
	const steps = [
		() => { xs = []; os = [{ id: 3, t: 'cd' }, { id: 6, t: 'b' }, { id: 1, t: 'cd' }]; tag = 'b'; },
		() => { a = 2; b = 4; xs = [1, 2, 5, 4, 3]; os = [{ id: 1, t: 'a' }, { id: 3, t: 'b' }, { id: 6, t: 'q' }]; o = null; },
	];
	let step = 0;
</script>

<output><div style={f ? 'display: none' : null} style:color|important={f ? 'red' : null}>s</div></output>
<button onclick={() => steps[step++]()}>next</button>
