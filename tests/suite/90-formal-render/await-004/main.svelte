<script>
	let a = $state(7);
	let b = $state(1);
	let s = $state('q');
	let f = $state(true);
	let xs = $state([]);
	let os = $state([{ id: 1, t: 'b' }, { id: 6, t: 'a' }, { id: 2, t: 'b' }]);
	let o = $state({ id: 6, t: 'cd' });
	let tag = $state('b');
	const steps = [
		() => { b = 9; s = 'x y'; xs = [3, 6, 5, 1]; os = [{ id: 1, t: 'a' }, { id: 6, t: 'a' }, { id: 2, t: 'b' }]; o = { id: 7, t: 'b' }; },
		() => { s = 'a'; xs = [6, 1]; os = [{ id: 6, t: 'b' }, { id: 2, t: 'q' }, { id: 1, t: 'a' }]; o = { id: 7, t: 'cd' }; },
		() => { b = 1; xs = [1, 6]; o = { id: 1, t: 'q' }; tag = 'div'; },
		() => { s = 'b'; f = false; xs = [1]; os = [{ id: 6, t: 'b' }, { id: 2, t: 'q' }, { id: 9, t: 'n' }]; },
	];
	let step = 0;
</script>

<output><div>{#await os then v}<span>{v.length}</span>{/await}</div></output>
<button onclick={() => steps[step++]()}>next</button>
