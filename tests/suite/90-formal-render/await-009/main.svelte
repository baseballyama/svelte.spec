<script>
	let a = $state(8);
	let b = $state(3);
	let s = $state('x y');
	let f = $state(false);
	let xs = $state([3, 6]);
	let os = $state([{ id: 3, t: 'x y' }, { id: 5, t: 'q' }, { id: 1, t: 'x y' }, { id: 6, t: 'q' }]);
	let o = $state({ id: 8, t: 'cd' });
	let tag = $state('b');
	const steps = [
		() => { a = 0; s = 'a'; f = true; xs = [6, 8, 3, 7]; os = [{ id: 9, t: 'n' }, { id: 3, t: 'x y' }]; },
		() => { xs = [8, 3, 7, 6]; os = [{ id: 9, t: 'x y' }]; o = { id: 1, t: 'q' }; tag = 'span'; },
		() => { a = 7; b = 7; s = 'cd'; xs = [3, 8, 7]; os = [{ id: 9, t: 'a' }]; tag = 'section'; },
	];
	let step = 0;
</script>

<output><div>{#await os then v}<span>{v}</span>{/await}</div></output>
<button onclick={() => steps[step++]()}>next</button>
