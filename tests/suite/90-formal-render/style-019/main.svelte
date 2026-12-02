<script>
	let a = $state(7);
	let b = $state(6);
	let s = $state('x y');
	let f = $state(false);
	let xs = $state([1, 3]);
	let os = $state([{ id: 6, t: 'x y' }, { id: 3, t: 'a' }]);
	let o = $state({ id: 3, t: 'q' });
	let tag = $state(null);
	const steps = [
		() => { b = 7; s = 'a'; xs = [3, 1]; },
		() => { b = 1; s = 'x y'; xs = [3]; os = [{ id: 6, t: 'cd' }]; o = { id: 6, t: 'x y' }; },
	];
	let step = 0;
</script>

<output><div style={f ? 'display: none' : null} style:color|important={f ? 'red' : null} style:background-color={a > 4 ? 'green' : 'yellow'}>s</div></output>
<button onclick={() => steps[step++]()}>next</button>
