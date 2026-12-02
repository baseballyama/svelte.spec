<script>
	let a = $state(8);
	let b = $state(7);
	let s = $state('b');
	let f = $state(true);
	let xs = $state([]);
	let os = $state([{ id: 3, t: 'a' }, { id: 1, t: 'a' }, { id: 5, t: 'cd' }]);
	let o = $state({ id: 2, t: 'a' });
	let tag = $state('svg');
	const steps = [
		() => { a = 4; os = [{ id: 3, t: 'a' }, { id: 1, t: 'a' }]; o = null; },
		() => { s = 'cd'; f = false; xs = [2, 6, 5]; os = [{ id: 4, t: 'x y' }, { id: 3, t: 'a' }, { id: 1, t: 'q' }, { id: 5, t: 'a' }]; },
	];
	let step = 0;
</script>

<output><div>{#key s}x{f}{/key}</div></output>
<button onclick={() => steps[step++]()}>next</button>
