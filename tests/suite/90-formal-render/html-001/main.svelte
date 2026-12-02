<script>
	let a = $state(9);
	let b = $state(8);
	let s = $state('a');
	let f = $state(false);
	let xs = $state([4, 3]);
	let os = $state([{ id: 4, t: 'b' }, { id: 2, t: 'a' }, { id: 5, t: 'a' }]);
	let o = $state({ id: 9, t: 'a' });
	let tag = $state('section');
	const steps = [
		() => { a = 2; b = 5; xs = [4]; os = [{ id: 5, t: 'a' }, { id: 4, t: 'b' }, { id: 2, t: 'cd' }, { id: 9, t: 'n' }]; },
		() => { b = 8; xs = [4, 8, 7]; os = [{ id: 2, t: 'b' }, { id: 4, t: 'cd' }, { id: 5, t: 'q' }, { id: 9, t: 'x y' }]; o = null; },
		() => { a = 8; s = 'b'; xs = [4, 8]; os = [{ id: 5, t: 'q' }, { id: 4, t: 'b' }, { id: 2, t: 'b' }, { id: 9, t: 'n' }]; o = { id: 4, t: 'a' }; },
		() => { s = 'cd'; xs = [4, 7, 8]; os = [{ id: 4, t: 'b' }, { id: 2, t: 'x y' }, { id: 9, t: 'n' }, { id: 5, t: 'q' }]; o = null; },
	];
	let step = 0;
</script>

<output><div>[{@html s}]</div></output>
<button onclick={() => steps[step++]()}>next</button>
