<script>
	let a = $state(8);
	let b = $state(0);
	let s = $state('q');
	let f = $state(true);
	let xs = $state([1]);
	let os = $state([]);
	let o = $state({ id: 8, t: 'b' });
	let tag = $state('span');
	const steps = [
		() => { a = 5; b = 8; f = false; os = [{ id: 2, t: 'x y' }]; o = { id: 7, t: 'a' }; },
		() => { a = 0; b = 4; xs = [6, 5, 3, 1, 2]; tag = 'b'; },
	];
	let step = 0;
</script>

<output><div style:color|important={f ? 'red' : null} style:background-color={a > 4 ? 'green' : 'yellow'}>s</div></output>
<button onclick={() => steps[step++]()}>next</button>
