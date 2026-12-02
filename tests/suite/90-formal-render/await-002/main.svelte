<script>
	let a = $state(5);
	let b = $state(2);
	let s = $state('cd');
	let f = $state(false);
	let xs = $state([3, 6]);
	let os = $state([{ id: 2, t: 'q' }, { id: 6, t: 'x y' }]);
	let o = $state({ id: 6, t: 'q' });
	let tag = $state('svg');
	const steps = [
		() => { s = 'b'; f = true; xs = [3, 8, 7]; os = [{ id: 5, t: 'b' }, { id: 4, t: 'b' }]; o = { id: 4, t: 'q' }; },
		() => { b = 4; s = 'q'; xs = [3, 7, 8]; os = [{ id: 6, t: 'cd' }, { id: 1, t: 'a' }, { id: 2, t: 'a' }, { id: 5, t: 'q' }, { id: 3, t: 'b' }]; tag = 'div'; },
		() => { a = 6; b = 5; s = 'a'; xs = [7, 3]; os = [{ id: 4, t: 'q' }, { id: 1, t: 'b' }, { id: 2, t: 'x y' }, { id: 6, t: 'b' }, { id: 5, t: 'cd' }]; },
	];
	let step = 0;
</script>

<output><div>{#await os then v}<span>{v}</span>{/await}</div></output>
<button onclick={() => steps[step++]()}>next</button>
