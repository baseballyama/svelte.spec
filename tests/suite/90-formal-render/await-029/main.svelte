<script>
	let a = $state(4);
	let b = $state(7);
	let s = $state('cd');
	let f = $state(true);
	let xs = $state([3, 6, 4]);
	let os = $state([{ id: 3, t: 'b' }, { id: 6, t: 'x y' }, { id: 2, t: 'q' }, { id: 1, t: 'q' }]);
	let o = $state(null);
	let tag = $state('div');
	const steps = [
		() => { b = 8; xs = [3, 6]; os = [{ id: 6, t: 'cd' }, { id: 1, t: 'q' }, { id: 3, t: 'b' }, { id: 9, t: 'n' }, { id: 2, t: 'q' }]; o = { id: 8, t: 'q' }; },
		() => { s = 'b'; xs = [7, 3, 8]; os = [{ id: 9, t: 'n' }, { id: 6, t: 'cd' }]; tag = null; },
	];
	let step = 0;
</script>

<output><div>{#await a then v}<span>{v.length}</span>{/await}</div></output>
<button onclick={() => steps[step++]()}>next</button>
