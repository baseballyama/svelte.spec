<script>
	let a = $state(4);
	let b = $state(7);
	let s = $state('x y');
	let f = $state(true);
	let xs = $state([]);
	let os = $state([{ id: 3, t: 'x y' }, { id: 5, t: 'b' }, { id: 2, t: 'q' }, { id: 4, t: 'cd' }]);
	let o = $state({ id: 9, t: 'x y' });
	let tag = $state('b');
	const steps = [
		() => { o = null; },
		() => { s = 'a'; os = [{ id: 3, t: 'x y' }, { id: 9, t: 'n' }, { id: 5, t: 'b' }]; tag = 'span'; },
		() => { s = 'q'; f = false; os = [{ id: 9, t: 'n' }, { id: 3, t: 'cd' }, { id: 5, t: 'b' }]; },
		() => { a = 8; b = 9; xs = [6, 5]; os = [{ id: 3, t: 'a' }, { id: 4, t: 'cd' }, { id: 6, t: 'b' }, { id: 2, t: 'x y' }, { id: 1, t: 'b' }]; o = { id: 4, t: 'cd' }; tag = 'svg'; },
	];
	let step = 0;
</script>

<output><ul>{#each xs as x, i (x)}<li>{x}:{i}</li><div data-v={b % 2 === 0}><div data-v={i % 3}><b>{b * 2 % 2 === 0}</b></div></div>{/each}</ul></output>
<button onclick={() => steps[step++]()}>next</button>
