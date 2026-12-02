<script>
	let a = $state(3);
	let b = $state(6);
	let s = $state('a');
	let f = $state(false);
	let xs = $state([6, 5, 2]);
	let os = $state([{ id: 5, t: 'a' }, { id: 4, t: 'b' }, { id: 2, t: 'a' }]);
	let o = $state({ id: 8, t: 'q' });
	let tag = $state('b');
	const steps = [
		() => { a = 0; b = 3; s = 'cd'; xs = [7, 6]; o = { id: 5, t: 'a' }; tag = 'span'; },
		() => { s = 'a'; xs = [7]; os = [{ id: 9, t: 'n' }, { id: 4, t: 'a' }, { id: 5, t: 'b' }]; o = { id: 6, t: 'q' }; tag = null; },
		() => { a = 2; s = 'q'; os = [{ id: 5, t: 'x y' }, { id: 9, t: 'n' }, { id: 4, t: 'b' }]; o = null; },
		() => { a = 3; b = 6; xs = []; },
	];
	let step = 0;
</script>

<output><div>{#await s then v}<span>{v.length}</span>{/await}</div></output>
<button onclick={() => steps[step++]()}>next</button>
