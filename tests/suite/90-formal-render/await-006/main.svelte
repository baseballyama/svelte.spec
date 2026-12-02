<script>
	let a = $state(0);
	let b = $state(4);
	let s = $state('x y');
	let f = $state(false);
	let xs = $state([6, 3, 2, 4, 5]);
	let os = $state([{ id: 2, t: 'a' }, { id: 1, t: 'x y' }, { id: 4, t: 'q' }, { id: 5, t: 'a' }, { id: 3, t: 'x y' }]);
	let o = $state({ id: 2, t: 'q' });
	let tag = $state(null);
	const steps = [
		() => { s = 'q'; xs = [4, 6, 7, 3, 2]; os = [{ id: 1, t: 'b' }, { id: 4, t: 'cd' }, { id: 2, t: 'a' }]; o = { id: 1, t: 'b' }; tag = 'svg'; },
		() => { a = 9; s = 'a'; xs = []; os = [{ id: 1, t: 'a' }]; },
		() => { o = { id: 6, t: 'b' }; },
		() => { b = 6; s = 'q'; os = [{ id: 1, t: 'a' }, { id: 9, t: 'n' }]; o = { id: 2, t: 'b' }; },
	];
	let step = 0;
</script>

<output><div>{#await s then v}<span>{v + ''}</span>{/await}</div></output>
<button onclick={() => steps[step++]()}>next</button>
