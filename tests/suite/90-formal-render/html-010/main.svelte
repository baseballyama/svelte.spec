<script>
	let a = $state(5);
	let b = $state(9);
	let s = $state('b');
	let f = $state(true);
	let xs = $state([3, 6, 2]);
	let os = $state([{ id: 6, t: 'cd' }, { id: 2, t: 'q' }, { id: 4, t: 'q' }, { id: 1, t: 'a' }]);
	let o = $state({ id: 4, t: 'a' });
	let tag = $state('section');
	const steps = [
		() => { xs = [3]; os = [{ id: 2, t: 'q' }, { id: 6, t: 'cd' }, { id: 9, t: 'n' }]; o = { id: 2, t: 'q' }; },
		() => { a = 7; os = [{ id: 9, t: 'n' }, { id: 2, t: 'q' }]; },
		() => { f = false; xs = [3, 8, 7]; tag = 'div'; },
	];
	let step = 0;
</script>

<output><div>[{@html a}]</div></output>
<button onclick={() => steps[step++]()}>next</button>
