<script>
	let a = $state(9);
	let b = $state(0);
	let s = $state('a');
	let f = $state(false);
	let xs = $state([5, 1]);
	let os = $state([{ id: 6, t: 'b' }, { id: 5, t: 'x y' }, { id: 2, t: 'a' }, { id: 4, t: 'b' }]);
	let o = $state({ id: 1, t: 'q' });
	let tag = $state('section');
	const steps = [
		() => { a = 8; b = 2; xs = [7, 5, 1]; os = [{ id: 6, t: 'a' }, { id: 5, t: 'x y' }, { id: 2, t: 'q' }]; },
		() => { b = 0; f = true; xs = [1, 8, 5, 7]; os = [{ id: 2, t: 'cd' }, { id: 3, t: 'q' }, { id: 6, t: 'a' }]; o = null; },
	];
	let step = 0;
</script>

<output><div>{#await s then v}<span>{v + ''}</span>{/await}</div></output>
<button onclick={() => steps[step++]()}>next</button>
