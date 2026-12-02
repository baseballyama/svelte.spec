<script>
	let a = $state(7);
	let b = $state(6);
	let s = $state('q');
	let f = $state(true);
	let xs = $state([5, 4, 3]);
	let os = $state([{ id: 6, t: 'cd' }, { id: 5, t: 'b' }, { id: 1, t: 'b' }, { id: 4, t: 'q' }, { id: 3, t: 'cd' }]);
	let o = $state({ id: 6, t: 'b' });
	let tag = $state('div');
	const steps = [
		() => { a = 8; b = 4; s = 'a'; os = [{ id: 5, t: 'b' }, { id: 1, t: 'b' }, { id: 6, t: 'cd' }]; tag = 'section'; },
		() => { a = 6; xs = [6, 5, 2]; os = [{ id: 5, t: 'b' }, { id: 9, t: 'n' }]; },
		() => { a = 4; s = 'q'; xs = [5, 6, 2, 7]; os = []; tag = 'svg'; },
	];
	let step = 0;
</script>

<output><div style:color={f ? 'red' : null} style:background-color={a > 4 ? 'green' : 'yellow'}>s</div></output>
<button onclick={() => steps[step++]()}>next</button>
