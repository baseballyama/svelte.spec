<script>
	let a = $state(0);
	let b = $state(7);
	let s = $state('x y');
	let f = $state(false);
	let xs = $state([4, 2, 5]);
	let os = $state([{ id: 1, t: 'x y' }, { id: 4, t: 'q' }]);
	let o = $state({ id: 5, t: 'q' });
	let tag = $state('div');
	const steps = [
		() => { a = 8; b = 2; f = true; xs = [5, 7, 2, 4, 8]; os = [{ id: 1, t: 'x y' }, { id: 4, t: 'q' }, { id: 9, t: 'n' }]; o = { id: 6, t: 'q' }; },
		() => { xs = [7, 5]; o = { id: 3, t: 'a' }; tag = 'b'; },
		() => { b = 5; s = 'q'; f = false; xs = [5, 7]; os = [{ id: 9, t: 'n' }, { id: 4, t: 'cd' }, { id: 1, t: 'x y' }]; o = { id: 6, t: 'b' }; tag = 'div'; },
		() => { a = 3; b = 7; xs = [7, 8, 5]; tag = 'svg'; },
	];
	let step = 0;
</script>

<output><span class class:p={f}>{a}</span></output>
<button onclick={() => steps[step++]()}>next</button>
