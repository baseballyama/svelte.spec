<script>
	let a = $state(7);
	let b = $state(6);
	let s = $state('x y');
	let f = $state(true);
	let xs = $state([4, 2, 5, 6]);
	let os = $state([{ id: 2, t: 'x y' }, { id: 1, t: 'x y' }, { id: 5, t: 'a' }, { id: 3, t: 'cd' }, { id: 6, t: 'q' }]);
	let o = $state({ id: 7, t: 'x y' });
	let tag = $state(null);
	const steps = [
		() => { os = [{ id: 1, t: 'x y' }, { id: 2, t: 'x y' }]; o = { id: 1, t: 'b' }; tag = 'div'; },
		() => { b = 4; s = 'b'; f = false; xs = [2, 4, 8, 7]; },
		() => { a = 2; os = [{ id: 4, t: 'cd' }, { id: 6, t: 'x y' }, { id: 1, t: 'cd' }, { id: 5, t: 'b' }, { id: 2, t: 'q' }]; o = { id: 8, t: 'b' }; tag = 'svg'; },
	];
	let step = 0;
</script>

<output><div data-q="{s}" data-n={b} id="k">x{a + 2 > 4 ? 'big' : 'small'}</div></output>
<button onclick={() => steps[step++]()}>next</button>
