<script>
	let a = $state(3);
	let b = $state(7);
	let s = $state('cd');
	let f = $state(true);
	let xs = $state([2, 4]);
	let os = $state([{ id: 1, t: 'b' }, { id: 5, t: 'b' }, { id: 2, t: 'a' }]);
	let o = $state({ id: 3, t: 'a' });
	let tag = $state(null);
	const steps = [
		() => { s = 'q'; xs = [7, 2]; os = [{ id: 5, t: 'q' }, { id: 6, t: 'x y' }]; o = { id: 5, t: 'cd' }; },
		() => { a = 9; b = 9; s = 'cd'; xs = [7, 2, 8]; os = []; o = { id: 9, t: 'x y' }; tag = 'b'; },
		() => { a = 7; b = 0; xs = [2, 7]; tag = null; },
	];
	let step = 0;
</script>

<output><div id="k" aria-label="n{a + 3}-{s + '!'}">y z{a}</div></output>
<button onclick={() => steps[step++]()}>next</button>
