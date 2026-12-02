<script>
	let a = $state(8);
	let b = $state(0);
	let s = $state('a');
	let f = $state(false);
	let xs = $state([5, 1, 4, 2]);
	let os = $state([{ id: 5, t: 'cd' }, { id: 3, t: 'b' }, { id: 6, t: 'x y' }, { id: 1, t: 'a' }]);
	let o = $state({ id: 4, t: 'cd' });
	let tag = $state('span');
	const steps = [
		() => { a = 0; b = 7; f = true; xs = [1, 5]; os = []; o = { id: 8, t: 'a' }; tag = 'div'; },
		() => { a = 9; b = 5; f = false; xs = [4]; o = null; },
		() => { a = 1; s = 'cd'; xs = [7, 8, 4]; os = [{ id: 3, t: 'cd' }, { id: 4, t: 'cd' }, { id: 1, t: 'q' }, { id: 5, t: 'x y' }]; o = { id: 1, t: 'x y' }; tag = 'b'; },
	];
	let step = 0;
</script>

<output><div>{#await s then v}<span>{v.length}</span>{/await}</div></output>
<button onclick={() => steps[step++]()}>next</button>
