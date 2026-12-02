<script>
	let a = $state(9);
	let b = $state(0);
	let s = $state('a');
	let f = $state(true);
	let xs = $state([6, 4, 1, 5, 3]);
	let os = $state([{ id: 5, t: 'cd' }, { id: 3, t: 'a' }, { id: 1, t: 'a' }, { id: 6, t: 'a' }]);
	let o = $state({ id: 2, t: 'a' });
	let tag = $state('span');
	const steps = [
		() => { b = 6; s = 'b'; f = false; xs = [1, 7, 4, 6, 5]; os = [{ id: 3, t: 'a' }, { id: 5, t: 'cd' }, { id: 9, t: 'n' }, { id: 1, t: 'a' }]; o = null; },
		() => { a = 1; b = 3; s = 'q'; f = true; xs = [1, 8, 7]; os = [{ id: 3, t: 'a' }, { id: 5, t: 'cd' }]; },
		() => { a = 2; s = 'x y'; xs = [1]; os = [{ id: 6, t: 'q' }, { id: 5, t: 'b' }, { id: 3, t: 'x y' }, { id: 2, t: 'x y' }]; o = { id: 8, t: 'a' }; tag = 'section'; },
	];
	let step = 0;
</script>

<output><div title={f ? null : 'm n'} aria-label="n{b * 2}-{s}" data-q="{s}"><em>e</em>{a + 2}</div></output>
<button onclick={() => steps[step++]()}>next</button>
