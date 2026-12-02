<script>
	let a = $state(1);
	let b = $state(1);
	let s = $state('q');
	let f = $state(false);
	let xs = $state([6, 3, 2, 1]);
	let os = $state([{ id: 4, t: 'b' }, { id: 3, t: 'x y' }, { id: 2, t: 'x y' }, { id: 5, t: 'x y' }, { id: 1, t: 'b' }]);
	let o = $state({ id: 4, t: 'a' });
	let tag = $state('svg');
	const steps = [
		() => { a = 2; s = 'cd'; xs = [8, 3, 6, 1, 7, 2]; os = [{ id: 3, t: 'x y' }, { id: 6, t: 'x y' }, { id: 2, t: 'a' }, { id: 5, t: 'cd' }]; },
		() => { a = 3; b = 4; xs = [2, 8, 6, 3, 7, 1]; os = [{ id: 9, t: 'n' }, { id: 3, t: 'x y' }]; tag = 'section'; },
		() => { a = 0; s = 'q'; f = true; xs = [2, 6, 3, 8]; os = [{ id: 9, t: 'x y' }]; o = null; tag = null; },
	];
	let step = 0;
</script>

<output><div data-n={a * 2} title={f ? null : a * 2 > 4 ? 'big' : 'small'} id="k" aria-label="n{xs.length}-{s + '!'}"><em>e</em>{xs.length}</div></output>
<button onclick={() => steps[step++]()}>next</button>
