<script>
	let a = $state(3);
	let b = $state(9);
	let s = $state('x y');
	let f = $state(true);
	let xs = $state([]);
	let os = $state([]);
	let o = $state(null);
	let tag = $state(null);
	const steps = [
		() => { b = 1; xs = [3, 2, 6, 4]; },
		() => { a = 5; },
		() => { xs = [7, 6, 3, 4, 2]; o = { id: 1, t: 'q' }; },
		() => { b = 4; s = 'cd'; xs = [5, 3, 2, 6]; os = [{ id: 6, t: 'q' }, { id: 4, t: 'x y' }, { id: 2, t: 'b' }, { id: 1, t: 'q' }]; },
	];
	let step = 0;
</script>

<output><div>{#await os then v}<span>{v}</span>{/await}</div></output>
<button onclick={() => steps[step++]()}>next</button>
