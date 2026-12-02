<script>
	let a = $state(2);
	let b = $state(3);
	let s = $state('b');
	let f = $state(false);
	let xs = $state([]);
	let os = $state([]);
	let o = $state({ id: 5, t: 'cd' });
	let tag = $state('div');
	const steps = [
		() => { a = 4; s = 'cd'; f = true; os = [{ id: 6, t: 'q' }, { id: 5, t: 'a' }, { id: 2, t: 'q' }]; tag = 'section'; },
		() => { a = 1; s = 'a'; xs = [2, 4, 3, 6]; os = [{ id: 6, t: 'q' }, { id: 9, t: 'n' }]; o = { id: 2, t: 'cd' }; tag = 'span'; },
		() => { a = 5; f = false; xs = [6]; os = [{ id: 6, t: 'a' }]; },
		() => { b = 8; s = 'cd'; xs = [7, 6]; os = [{ id: 6, t: 'x y' }]; o = { id: 6, t: 'b' }; },
	];
	let step = 0;
</script>

<output><div id="k" aria-label="n{b + 2}-{'m n'}" title={f ? null : s} hidden><div><em>e</em>{!f}</div></div></output>
<button onclick={() => steps[step++]()}>next</button>
