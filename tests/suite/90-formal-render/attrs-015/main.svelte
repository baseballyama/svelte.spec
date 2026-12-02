<script>
	let a = $state(4);
	let b = $state(5);
	let s = $state('b');
	let f = $state(false);
	let xs = $state([6, 3, 4, 2, 1]);
	let os = $state([{ id: 4, t: 'a' }, { id: 3, t: 'b' }, { id: 5, t: 'b' }, { id: 1, t: 'a' }, { id: 6, t: 'x y' }]);
	let o = $state(null);
	let tag = $state('section');
	const steps = [
		() => { xs = [4, 3, 7, 2, 1, 6]; os = [{ id: 3, t: 'b' }, { id: 5, t: 'x y' }, { id: 4, t: 'b' }, { id: 1, t: 'q' }]; tag = 'div'; },
		() => { f = true; os = [{ id: 4, t: 'b' }, { id: 3, t: 'q' }, { id: 1, t: 'cd' }, { id: 5, t: 'x y' }]; },
		() => { a = 9; s = 'cd'; f = false; os = [{ id: 3, t: 'x y' }, { id: 4, t: 'b' }, { id: 1, t: 'cd' }, { id: 5, t: 'x y' }]; },
		() => { s = 'x y'; f = true; xs = []; os = [{ id: 4, t: 'b' }, { id: 1, t: 'cd' }, { id: 3, t: 'x y' }]; },
	];
	let step = 0;
</script>

<output><div data-q="{s}" aria-label="n{a}-{s}" data-n={a + 2}>w{xs.length}</div></output>
<button onclick={() => steps[step++]()}>next</button>
