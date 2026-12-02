<script>
	let a = $state(4);
	let b = $state(5);
	let s = $state('q');
	let f = $state(false);
	let xs = $state([5, 1]);
	let os = $state([{ id: 5, t: 'a' }, { id: 2, t: 'a' }, { id: 4, t: 'q' }, { id: 1, t: 'x y' }, { id: 6, t: 'b' }]);
	let o = $state({ id: 9, t: 'a' });
	let tag = $state(null);
	const steps = [
		() => { xs = [6, 3, 4, 5, 2]; os = [{ id: 4, t: 'b' }, { id: 2, t: 'x y' }, { id: 9, t: 'n' }, { id: 5, t: 'a' }]; },
		() => { b = 0; xs = [5, 8, 4, 3, 7, 6]; os = [{ id: 4, t: 'b' }, { id: 2, t: 'x y' }]; o = null; },
	];
	let step = 0;
</script>

<output><div style:color={f ? 'red' : null} style:background-color={a > 4 ? 'green' : 'yellow'}>s</div></output>
<button onclick={() => steps[step++]()}>next</button>
