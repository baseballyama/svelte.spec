<script>
	let a = $state(3);
	let b = $state(1);
	let s = $state('a');
	let f = $state(false);
	let xs = $state([6, 2, 3, 5, 1]);
	let os = $state([{ id: 6, t: 'q' }, { id: 5, t: 'cd' }]);
	let o = $state(null);
	let tag = $state(null);
	const steps = [
		() => { xs = [3, 6, 2, 5]; os = [{ id: 6, t: 'x y' }]; },
		() => { a = 8; b = 4; xs = [3, 2, 6]; os = [{ id: 6, t: 'b' }]; },
		() => { a = 9; b = 2; xs = [2, 6, 7, 3]; os = [{ id: 6, t: 'cd' }]; o = { id: 3, t: 'q' }; tag = 'b'; },
	];
	let step = 0;
</script>

<output><div data-n={xs.length} hidden><b>{a % 3}</b></div></output>
<button onclick={() => steps[step++]()}>next</button>
