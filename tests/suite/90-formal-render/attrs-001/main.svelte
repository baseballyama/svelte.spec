<script>
	let a = $state(3);
	let b = $state(0);
	let s = $state('a');
	let f = $state(true);
	let xs = $state([6, 3, 5, 2]);
	let os = $state([{ id: 6, t: 'x y' }, { id: 2, t: 'q' }, { id: 3, t: 'x y' }, { id: 1, t: 'cd' }, { id: 4, t: 'cd' }]);
	let o = $state({ id: 3, t: 'cd' });
	let tag = $state(null);
	const steps = [
		() => { f = false; xs = [8, 7, 6]; os = [{ id: 1, t: 'cd' }, { id: 6, t: 'x y' }, { id: 4, t: 'a' }, { id: 2, t: 'b' }, { id: 3, t: 'b' }, { id: 9, t: 'n' }]; o = { id: 9, t: 'a' }; },
		() => { a = 4; s = 'b'; f = true; xs = [8, 7]; os = [{ id: 6, t: 'x y' }, { id: 4, t: 'a' }, { id: 2, t: 'a' }, { id: 9, t: 'n' }, { id: 1, t: 'x y' }]; o = null; },
		() => { a = 7; b = 1; f = false; xs = [8]; os = [{ id: 4, t: 'q' }, { id: 9, t: 'n' }, { id: 6, t: 'x y' }]; },
		() => { a = 8; b = 9; os = [{ id: 4, t: 'x y' }, { id: 9, t: 'n' }]; tag = 'span'; },
	];
	let step = 0;
</script>

<output><div data-q="{b + 2 > 4 ? 'big' : 'small'}" aria-label="n{b % 3}-{s}" id="k" title={f ? null : s}>w{xs.length}</div></output>
<button onclick={() => steps[step++]()}>next</button>
