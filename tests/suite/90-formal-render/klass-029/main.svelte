<script>
	let a = $state(1);
	let b = $state(9);
	let s = $state('b');
	let f = $state(false);
	let xs = $state([4, 2, 6, 5]);
	let os = $state([{ id: 6, t: 'x y' }, { id: 3, t: 'q' }, { id: 2, t: 'b' }, { id: 4, t: 'q' }]);
	let o = $state(null);
	let tag = $state('svg');
	const steps = [
		() => { b = 1; s = 'q'; xs = [6, 4, 5, 7, 2]; os = [{ id: 6, t: 'x y' }]; },
		() => { a = 9; b = 2; xs = [8, 5, 7, 4, 2, 6]; os = [{ id: 6, t: 'q' }]; tag = 'div'; },
		() => { b = 0; xs = [5, 7, 8]; os = [{ id: 5, t: 'x y' }]; o = { id: 2, t: 'cd' }; tag = null; },
	];
	let step = 0;
</script>

<output><span class="" class:big={f} class:z={f}>{a}</span></output>
<button onclick={() => steps[step++]()}>next</button>
