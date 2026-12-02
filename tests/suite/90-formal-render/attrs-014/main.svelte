<script>
	let a = $state(6);
	let b = $state(0);
	let s = $state('x y');
	let f = $state(false);
	let xs = $state([5, 1, 6]);
	let os = $state([{ id: 1, t: 'a' }, { id: 4, t: 'cd' }, { id: 2, t: 'a' }, { id: 3, t: 'cd' }, { id: 6, t: 'cd' }]);
	let o = $state({ id: 7, t: 'x y' });
	let tag = $state('section');
	const steps = [
		() => { a = 9; b = 2; s = 'q'; xs = [7, 8, 5]; os = [{ id: 5, t: 'cd' }, { id: 6, t: 'a' }]; o = { id: 6, t: 'a' }; },
		() => { b = 8; xs = [7, 8]; os = [{ id: 9, t: 'n' }, { id: 5, t: 'cd' }, { id: 6, t: 'a' }]; tag = 'div'; },
		() => { a = 8; b = 2; xs = [8, 7]; os = [{ id: 9, t: 'x y' }]; tag = 'b'; },
		() => { s = 'b'; f = true; xs = [8]; os = [{ id: 2, t: 'x y' }, { id: 3, t: 'cd' }]; o = null; },
	];
	let step = 0;
</script>

<output><div aria-label="n{xs.length}-{s}" hidden title={f ? null : xs.length > 4 ? 'big' : 'small'} id="k"><div data-v={a + 2}>{s + '!'}</div></div></output>
<button onclick={() => steps[step++]()}>next</button>
