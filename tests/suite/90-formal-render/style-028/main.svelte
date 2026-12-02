<script>
	let a = $state(7);
	let b = $state(4);
	let s = $state('b');
	let f = $state(false);
	let xs = $state([2]);
	let os = $state([]);
	let o = $state(null);
	let tag = $state('span');
	const steps = [
		() => { os = [{ id: 5, t: 'q' }]; tag = 'section'; },
		() => { b = 1; s = 'x y'; xs = [8, 2, 7]; o = { id: 3, t: 'b' }; tag = 'span'; },
		() => { b = 6; f = true; os = [{ id: 9, t: 'n' }, { id: 5, t: 'x y' }]; o = null; tag = null; },
	];
	let step = 0;
</script>

<output><div style={f ? 'display: none' : null} style:color={f ? 'red' : null}>s</div></output>
<button onclick={() => steps[step++]()}>next</button>
