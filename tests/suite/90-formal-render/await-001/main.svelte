<script>
	let a = $state(1);
	let b = $state(1);
	let s = $state('x y');
	let f = $state(true);
	let xs = $state([]);
	let os = $state([{ id: 1, t: 'q' }, { id: 3, t: 'x y' }]);
	let o = $state({ id: 5, t: 'x y' });
	let tag = $state(null);
	const steps = [
		() => { b = 0; s = 'b'; f = false; xs = [2, 5, 4, 3, 6]; os = [{ id: 3, t: 'x y' }, { id: 9, t: 'n' }, { id: 1, t: 'q' }]; o = { id: 3, t: 'x y' }; tag = 'section'; },
		() => { a = 9; b = 6; s = 'q'; f = true; xs = [5, 4, 1]; o = null; tag = 'b'; },
		() => { a = 0; xs = [5]; os = [{ id: 1, t: 'cd' }, { id: 3, t: 'q' }, { id: 9, t: 'cd' }]; tag = 'div'; },
	];
	let step = 0;
</script>

<output><div>{#await a then v}<span>{v}</span>{/await}</div></output>
<button onclick={() => steps[step++]()}>next</button>
