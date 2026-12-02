<script>
	let a = $state(0);
	let b = $state(4);
	let s = $state('b');
	let f = $state(false);
	let xs = $state([]);
	let os = $state([{ id: 4, t: 'cd' }, { id: 6, t: 'a' }, { id: 1, t: 'x y' }]);
	let o = $state({ id: 1, t: 'b' });
	let tag = $state('b');
	const steps = [
		() => { xs = [4]; os = [{ id: 4, t: 'cd' }, { id: 9, t: 'n' }]; tag = 'svg'; },
		() => { a = 5; },
	];
	let step = 0;
</script>

<output><div style={f ? 'display: none' : null} style:color={f ? 'red' : null} style:background-color={a > 4 ? 'green' : 'yellow'}>s</div></output>
<button onclick={() => steps[step++]()}>next</button>
