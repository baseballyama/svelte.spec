<script>
	let a = $state(1);
	let b = $state(2);
	let s = $state('x y');
	let f = $state(false);
	let xs = $state([1, 6]);
	let os = $state([{ id: 6, t: 'b' }, { id: 3, t: 'cd' }, { id: 1, t: 'q' }]);
	let o = $state({ id: 3, t: 'q' });
	let tag = $state('div');
	const steps = [
		() => { a = 0; b = 9; s = 'b'; f = true; xs = [1, 7, 6]; os = [{ id: 9, t: 'n' }, { id: 6, t: 'x y' }]; },
		() => { a = 9; b = 4; s = 'q'; xs = [5, 6]; os = [{ id: 9, t: 'cd' }]; o = null; },
	];
	let step = 0;
</script>

<output><div>{#await a then v}<span>{v}</span>{/await}</div></output>
<button onclick={() => steps[step++]()}>next</button>
