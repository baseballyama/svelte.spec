<script>
	let a = $state(8);
	let b = $state(8);
	let s = $state('cd');
	let f = $state(true);
	let xs = $state([1]);
	let os = $state([]);
	let o = $state({ id: 1, t: 'b' });
	let tag = $state('svg');
	const steps = [
		() => { s = 'q'; xs = []; o = { id: 5, t: 'cd' }; tag = 'span'; },
		() => { a = 0; s = 'b'; xs = [6, 1, 4, 2]; tag = 'b'; },
	];
	let step = 0;
</script>

<output><div style={f ? 'display: none' : null} style:color|important={f ? 'red' : null}>s</div></output>
<button onclick={() => steps[step++]()}>next</button>
