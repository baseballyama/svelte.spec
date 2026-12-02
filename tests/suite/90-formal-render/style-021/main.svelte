<script>
	let a = $state(2);
	let b = $state(6);
	let s = $state('q');
	let f = $state(true);
	let xs = $state([]);
	let os = $state([{ id: 6, t: 'b' }, { id: 4, t: 'cd' }, { id: 2, t: 'a' }]);
	let o = $state({ id: 8, t: 'cd' });
	let tag = $state(null);
	const steps = [
		() => { b = 7; os = [{ id: 4, t: 'x y' }, { id: 6, t: 'a' }, { id: 9, t: 'n' }]; o = { id: 2, t: 'b' }; tag = 'b'; },
		() => { b = 9; os = [{ id: 4, t: 'cd' }, { id: 3, t: 'x y' }]; tag = null; },
	];
	let step = 0;
</script>

<output><div style="color: blue; display: block" style:color={f ? 'red' : null} style:background-color={a > 4 ? 'green' : 'yellow'}>s</div></output>
<button onclick={() => steps[step++]()}>next</button>
