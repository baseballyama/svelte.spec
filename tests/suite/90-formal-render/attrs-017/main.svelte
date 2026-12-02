<script>
	let a = $state(3);
	let b = $state(1);
	let s = $state('q');
	let f = $state(false);
	let xs = $state([5, 3]);
	let os = $state([{ id: 5, t: 'b' }, { id: 2, t: 'a' }, { id: 6, t: 'b' }, { id: 4, t: 'a' }, { id: 3, t: 'b' }]);
	let o = $state({ id: 7, t: 'x y' });
	let tag = $state('svg');
	const steps = [
		() => { xs = [5]; o = null; tag = 'section'; },
		() => { a = 9; s = 'a'; xs = []; os = [{ id: 2, t: 'a' }, { id: 9, t: 'n' }, { id: 5, t: 'b' }, { id: 6, t: 'cd' }]; o = { id: 5, t: 'cd' }; tag = 'span'; },
		() => { a = 4; os = [{ id: 5, t: 'x y' }, { id: 9, t: 'n' }, { id: 2, t: 'q' }]; o = { id: 7, t: 'x y' }; tag = 'b'; },
		() => { f = true; xs = [1]; os = [{ id: 9, t: 'n' }, { id: 5, t: 'x y' }]; },
	];
	let step = 0;
</script>

<output><div data-n={a + 1} data-q="{a + 2 > 4 ? 'big' : 'small'}" hidden>{a}</div></output>
<button onclick={() => steps[step++]()}>next</button>
