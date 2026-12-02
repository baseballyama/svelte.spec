<script>
	let a = $state(4);
	let b = $state(9);
	let s = $state('b');
	let f = $state(false);
	let xs = $state([5]);
	let os = $state([{ id: 3, t: 'b' }]);
	let o = $state(null);
	let tag = $state(null);
	const steps = [
		() => { a = 2; xs = [5, 7, 8]; os = [{ id: 3, t: 'b' }, { id: 9, t: 'n' }]; },
		() => { a = 9; s = 'a'; xs = [7, 8, 5]; os = [{ id: 9, t: 'n' }, { id: 3, t: 'b' }]; },
		() => { a = 7; b = 0; s = 'cd'; f = true; xs = [8, 7, 5]; tag = 'b'; },
		() => { a = 4; b = 8; s = 'x y'; f = false; xs = [8]; o = { id: 5, t: 'b' }; },
	];
	let step = 0;
</script>

<output><div>{#await s then v}<span>{v.length}</span>{/await}</div></output>
<button onclick={() => steps[step++]()}>next</button>
