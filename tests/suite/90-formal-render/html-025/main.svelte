<script>
	let a = $state(2);
	let b = $state(8);
	let s = $state('cd');
	let f = $state(false);
	let xs = $state([6, 3]);
	let os = $state([{ id: 1, t: 'q' }, { id: 4, t: 'a' }, { id: 2, t: 'cd' }]);
	let o = $state({ id: 2, t: 'x y' });
	let tag = $state('svg');
	const steps = [
		() => { a = 6; b = 5; s = 'b'; f = true; xs = [6, 7]; os = [{ id: 4, t: 'x y' }, { id: 2, t: 'a' }, { id: 6, t: 'a' }]; o = { id: 4, t: 'q' }; tag = 'div'; },
		() => { a = 8; s = 'q'; xs = [7, 6]; os = [{ id: 2, t: 'a' }, { id: 4, t: 'q' }]; o = null; tag = 'section'; },
		() => { a = 5; b = 7; xs = []; os = [{ id: 2, t: 'q' }, { id: 9, t: 'n' }]; o = { id: 5, t: 'a' }; tag = null; },
	];
	let step = 0;
</script>

<output><div>{@html f ? null : s}</div></output>
<button onclick={() => steps[step++]()}>next</button>
