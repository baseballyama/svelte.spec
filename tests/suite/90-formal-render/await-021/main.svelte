<script>
	let a = $state(7);
	let b = $state(4);
	let s = $state('x y');
	let f = $state(true);
	let xs = $state([4, 6]);
	let os = $state([{ id: 2, t: 'a' }, { id: 4, t: 'b' }, { id: 6, t: 'q' }, { id: 1, t: 'a' }]);
	let o = $state({ id: 4, t: 'b' });
	let tag = $state('span');
	const steps = [
		() => { a = 5; s = 'a'; xs = [4]; os = [{ id: 9, t: 'n' }, { id: 6, t: 'q' }, { id: 4, t: 'b' }, { id: 2, t: 'x y' }, { id: 1, t: 'a' }]; o = { id: 2, t: 'b' }; },
		() => { a = 3; s = 'x y'; xs = [4, 8, 7]; os = [{ id: 9, t: 'n' }]; o = { id: 4, t: 'q' }; },
	];
	let step = 0;
</script>

<output><div>{#await s then v}<span>{v}</span>{/await}</div></output>
<button onclick={() => steps[step++]()}>next</button>
