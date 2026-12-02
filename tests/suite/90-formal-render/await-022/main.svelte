<script>
	let a = $state(9);
	let b = $state(3);
	let s = $state('cd');
	let f = $state(true);
	let xs = $state([2, 5, 4, 6]);
	let os = $state([]);
	let o = $state({ id: 6, t: 'q' });
	let tag = $state('section');
	const steps = [
		() => { b = 5; xs = [2]; os = [{ id: 1, t: 'a' }, { id: 2, t: 'x y' }]; },
		() => { b = 7; os = [{ id: 1, t: 'b' }, { id: 3, t: 'x y' }, { id: 2, t: 'b' }, { id: 5, t: 'cd' }, { id: 6, t: 'q' }]; o = { id: 9, t: 'q' }; },
		() => { b = 0; os = [{ id: 1, t: 'q' }]; },
	];
	let step = 0;
</script>

<output><div>{#await os then v}<span>{v.length}</span>{/await}</div></output>
<button onclick={() => steps[step++]()}>next</button>
