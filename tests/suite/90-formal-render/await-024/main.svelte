<script>
	let a = $state(4);
	let b = $state(4);
	let s = $state('cd');
	let f = $state(false);
	let xs = $state([2, 1, 4, 3]);
	let os = $state([]);
	let o = $state({ id: 8, t: 'x y' });
	let tag = $state('svg');
	const steps = [
		() => { a = 9; b = 1; xs = [7, 2, 1, 4, 3]; os = [{ id: 6, t: 'x y' }, { id: 2, t: 'x y' }, { id: 5, t: 'b' }]; o = null; tag = 'div'; },
		() => { a = 6; b = 0; s = 'a'; xs = [1, 4, 7, 3, 8, 2]; os = [{ id: 6, t: 'cd' }, { id: 9, t: 'n' }]; o = { id: 8, t: 'a' }; },
		() => { f = true; xs = [2, 1, 3, 4, 8, 7]; os = [{ id: 9, t: 'n' }, { id: 6, t: 'cd' }]; o = null; },
		() => { b = 6; xs = [1, 3, 2, 7, 4]; os = [{ id: 6, t: 'q' }, { id: 9, t: 'n' }]; o = { id: 3, t: 'cd' }; },
	];
	let step = 0;
</script>

<output><div>{#await s then v}<span>{v}</span>{/await}</div></output>
<button onclick={() => steps[step++]()}>next</button>
