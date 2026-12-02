<script>
	let a = $state(6);
	let b = $state(9);
	let s = $state('b');
	let f = $state(true);
	let xs = $state([4, 1, 2, 3, 5]);
	let os = $state([{ id: 2, t: 'cd' }, { id: 3, t: 'b' }, { id: 1, t: 'a' }]);
	let o = $state(null);
	let tag = $state('section');
	const steps = [
		() => { a = 3; b = 4; o = { id: 7, t: 'x y' }; tag = null; },
		() => { a = 4; b = 1; s = 'x y'; xs = [4, 1]; os = [{ id: 2, t: 'cd' }]; o = null; },
		() => { f = false; xs = [4, 8, 7]; },
		() => { b = 9; s = 'a'; xs = [8, 4, 7]; os = [{ id: 9, t: 'n' }, { id: 2, t: 'cd' }]; tag = 'svg'; },
	];
	let step = 0;
</script>

<output><div aria-label="n{b % 3}-{s + '!'}" id="k"><em>e</em>{a * 2 % 2 === 0}</div></output>
<button onclick={() => steps[step++]()}>next</button>
