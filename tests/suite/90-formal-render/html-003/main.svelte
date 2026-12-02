<script>
	let a = $state(9);
	let b = $state(2);
	let s = $state('a');
	let f = $state(false);
	let xs = $state([]);
	let os = $state([{ id: 5, t: 'x y' }, { id: 3, t: 'b' }, { id: 1, t: 'q' }, { id: 4, t: 'x y' }]);
	let o = $state({ id: 1, t: 'cd' });
	let tag = $state('div');
	const steps = [
		() => { a = 0; s = 'b'; os = [{ id: 5, t: 'x y' }, { id: 9, t: 'n' }, { id: 3, t: 'b' }]; },
		() => { s = 'cd'; xs = [5, 4]; os = [{ id: 5, t: 'q' }]; o = { id: 4, t: 'b' }; tag = null; },
		() => { f = true; os = [{ id: 2, t: 'x y' }, { id: 6, t: 'cd' }, { id: 4, t: 'a' }]; tag = 'div'; },
	];
	let step = 0;
</script>

<output><div>{@html a}</div></output>
<button onclick={() => steps[step++]()}>next</button>
