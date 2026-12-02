<script>
	let a = $state(7);
	let b = $state(3);
	let s = $state('cd');
	let f = $state(true);
	let xs = $state([5, 6, 1, 3, 4]);
	let os = $state([{ id: 4, t: 'q' }]);
	let o = $state(null);
	let tag = $state(null);
	const steps = [
		() => { b = 0; xs = [7, 8, 5]; os = [{ id: 4, t: 'q' }, { id: 9, t: 'n' }]; tag = 'div'; },
		() => { b = 8; f = false; xs = [6, 4, 3, 2, 5]; os = [{ id: 9, t: 'x y' }, { id: 4, t: 'q' }]; o = { id: 7, t: 'x y' }; tag = null; },
		() => { a = 9; s = 'a'; f = true; xs = [6, 8, 4, 7]; o = null; },
	];
	let step = 0;
</script>

<output><div>[{@html a}]</div></output>
<button onclick={() => steps[step++]()}>next</button>
