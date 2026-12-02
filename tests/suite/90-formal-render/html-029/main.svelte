<script>
	let a = $state(9);
	let b = $state(6);
	let s = $state('x y');
	let f = $state(true);
	let xs = $state([4, 3, 2, 6, 1]);
	let os = $state([{ id: 2, t: 'b' }, { id: 5, t: 'cd' }]);
	let o = $state({ id: 1, t: 'x y' });
	let tag = $state('span');
	const steps = [
		() => { xs = [8, 4, 7]; os = [{ id: 2, t: 'b' }, { id: 9, t: 'n' }]; o = null; },
		() => { a = 5; f = false; xs = [7, 4, 8]; tag = 'section'; },
	];
	let step = 0;
</script>

<output><div>[{@html s}]</div></output>
<button onclick={() => steps[step++]()}>next</button>
