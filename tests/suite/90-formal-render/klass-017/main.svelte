<script>
	let a = $state(2);
	let b = $state(9);
	let s = $state('cd');
	let f = $state(false);
	let xs = $state([6, 4, 5]);
	let os = $state([{ id: 1, t: 'cd' }, { id: 6, t: 'x y' }, { id: 3, t: 'b' }]);
	let o = $state({ id: 2, t: 'cd' });
	let tag = $state('div');
	const steps = [
		() => { a = 8; b = 8; f = true; xs = [8, 7, 6]; os = [{ id: 1, t: 'cd' }]; o = null; tag = null; },
		() => { a = 6; f = false; xs = [1, 2]; os = []; },
		() => { xs = [2, 4, 1, 6, 5]; os = [{ id: 1, t: 'cd' }]; o = { id: 6, t: 'cd' }; },
	];
	let step = 0;
</script>

<output><span class class:on={f} class:p={f}>{a}</span></output>
<button onclick={() => steps[step++]()}>next</button>
