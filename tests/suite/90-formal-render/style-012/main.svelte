<script>
	let a = $state(0);
	let b = $state(9);
	let s = $state('q');
	let f = $state(false);
	let xs = $state([1, 2]);
	let os = $state([{ id: 2, t: 'a' }, { id: 6, t: 'a' }, { id: 4, t: 'b' }]);
	let o = $state(null);
	let tag = $state('b');
	const steps = [
		() => { a = 5; b = 0; xs = [5, 1, 4, 2]; os = []; o = { id: 2, t: 'x y' }; },
		() => { xs = [2, 5, 6, 3]; os = [{ id: 4, t: 'b' }]; o = { id: 2, t: 'cd' }; tag = 'section'; },
	];
	let step = 0;
</script>

<output><div style={f ? 'display: none' : null} style:color={f ? 'red' : null} style:background-color={a > 4 ? 'green' : 'yellow'}>s</div></output>
<button onclick={() => steps[step++]()}>next</button>
