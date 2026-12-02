<script>
	let a = $state(0);
	let b = $state(4);
	let s = $state('x y');
	let f = $state(false);
	let xs = $state([2]);
	let os = $state([{ id: 3, t: 'a' }, { id: 5, t: 'b' }, { id: 1, t: 'x y' }, { id: 2, t: 'x y' }, { id: 4, t: 'a' }]);
	let o = $state(null);
	let tag = $state('b');
	const steps = [
		() => { b = 7; s = 'b'; xs = [8, 2, 7]; os = [{ id: 3, t: 'a' }, { id: 9, t: 'n' }, { id: 5, t: 'b' }]; tag = 'section'; },
		() => { s = 'a'; xs = [7, 2, 8]; os = [{ id: 6, t: 'b' }, { id: 3, t: 'x y' }, { id: 2, t: 'b' }]; tag = 'span'; },
		() => { a = 2; f = true; xs = [2, 7]; os = [{ id: 6, t: 'a' }, { id: 3, t: 'b' }, { id: 2, t: 'b' }]; o = { id: 5, t: 'cd' }; },
		() => { a = 5; s = 'cd'; xs = [8, 7, 2]; os = [{ id: 9, t: 'n' }, { id: 3, t: 'x y' }, { id: 6, t: 'a' }]; o = { id: 3, t: 'b' }; },
	];
	let step = 0;
</script>

<output><div>{#await s then v}<span>{v + ''}</span>{/await}</div></output>
<button onclick={() => steps[step++]()}>next</button>
