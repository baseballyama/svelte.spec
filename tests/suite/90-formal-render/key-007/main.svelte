<script>
	let a = $state(6);
	let b = $state(5);
	let s = $state('x y');
	let f = $state(true);
	let xs = $state([1, 6]);
	let os = $state([{ id: 5, t: 'cd' }, { id: 3, t: 'a' }, { id: 6, t: 'a' }, { id: 1, t: 'a' }]);
	let o = $state(null);
	let tag = $state('b');
	const steps = [
		() => { a = 3; s = 'a'; f = false; xs = [2, 1]; os = [{ id: 9, t: 'n' }, { id: 5, t: 'cd' }, { id: 3, t: 'a' }]; o = { id: 9, t: 'b' }; tag = 'svg'; },
		() => { a = 8; f = true; xs = [2, 7]; tag = 'div'; },
		() => { a = 3; b = 1; s = 'x y'; xs = [7, 2]; os = [{ id: 3, t: 'q' }, { id: 4, t: 'b' }, { id: 1, t: 'cd' }]; },
		() => { a = 1; xs = [8, 7]; os = [{ id: 3, t: 'x y' }]; o = { id: 3, t: 'q' }; tag = 'span'; },
	];
	let step = 0;
</script>

<output><div>{#key s}<div><i>{b + 1 > 3}</i></div>{/key}</div></output>
<button onclick={() => steps[step++]()}>next</button>
