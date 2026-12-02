<script>
	let a = $state(5);
	let b = $state(9);
	let s = $state('b');
	let f = $state(false);
	let xs = $state([4, 5, 3, 2, 1]);
	let os = $state([{ id: 2, t: 'a' }, { id: 3, t: 'a' }]);
	let o = $state({ id: 6, t: 'b' });
	let tag = $state('section');
	const steps = [
		() => { b = 3; f = true; os = [{ id: 2, t: 'a' }, { id: 9, t: 'n' }]; tag = 'b'; },
		() => { xs = [8, 4, 7]; os = [{ id: 2, t: 'a' }]; o = { id: 2, t: 'q' }; },
	];
	let step = 0;
</script>

<output><div>{#await s then v}<span>{v.length}</span>{/await}</div></output>
<button onclick={() => steps[step++]()}>next</button>
