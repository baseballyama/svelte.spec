<script>
	let a = $state(7);
	let b = $state(8);
	let s = $state('x y');
	let f = $state(false);
	let xs = $state([1, 3, 6]);
	let os = $state([{ id: 5, t: 'cd' }, { id: 6, t: 'q' }, { id: 1, t: 'cd' }]);
	let o = $state(null);
	let tag = $state('section');
	const steps = [
		() => { b = 3; s = 'a'; f = true; xs = [1, 6, 4]; tag = 'svg'; },
		() => { s = 'x y'; xs = [5, 1, 3, 2, 4]; os = [{ id: 6, t: 'q' }, { id: 5, t: 'cd' }, { id: 9, t: 'n' }]; o = { id: 8, t: 'q' }; tag = 'div'; },
	];
	let step = 0;
</script>

<output><div>[{@html a}]</div></output>
<button onclick={() => steps[step++]()}>next</button>
