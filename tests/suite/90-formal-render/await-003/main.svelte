<script>
	let a = $state(7);
	let b = $state(0);
	let s = $state('q');
	let f = $state(true);
	let xs = $state([6, 4, 1, 3]);
	let os = $state([{ id: 6, t: 'cd' }]);
	let o = $state({ id: 2, t: 'x y' });
	let tag = $state('svg');
	const steps = [
		() => { s = 'b'; f = false; xs = [4]; o = null; tag = 'b'; },
		() => { s = 'a'; os = [{ id: 5, t: 'q' }, { id: 6, t: 'cd' }]; o = { id: 3, t: 'b' }; tag = 'div'; },
		() => { a = 4; b = 4; f = true; xs = [4, 7]; os = [{ id: 5, t: 'q' }, { id: 9, t: 'n' }]; tag = 'section'; },
		() => { a = 9; b = 7; s = 'x y'; xs = [7, 4]; tag = 'svg'; },
	];
	let step = 0;
</script>

<output><div>{#await os then v}<span>{v.length}</span>{/await}</div></output>
<button onclick={() => steps[step++]()}>next</button>
