<script>
	let a = $state(6);
	let b = $state(4);
	let s = $state('q');
	let f = $state(false);
	let xs = $state([3, 1, 4, 6, 2]);
	let os = $state([{ id: 6, t: 'x y' }, { id: 4, t: 'a' }]);
	let o = $state(null);
	let tag = $state('svg');
	const steps = [
		() => { a = 4; s = 'a'; xs = [5, 1, 3]; os = [{ id: 6, t: 'x y' }]; },
		() => { b = 6; xs = [3, 5, 1]; o = { id: 5, t: 'cd' }; tag = null; },
		() => { b = 4; xs = [3, 5]; os = [{ id: 6, t: 'cd' }]; o = { id: 5, t: 'q' }; tag = 'div'; },
		() => { a = 1; b = 9; s = 'b'; f = true; xs = [8, 5, 3, 7]; os = []; o = null; tag = 'span'; },
	];
	let step = 0;
</script>

<output><span>n: {b > 2}</span><span>{a + 2} / {b + 1 > 4 ? 'big' : 'small'}</span><span>{s}</span></output>
<button onclick={() => steps[step++]()}>next</button>
