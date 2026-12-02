<script>
	let a = $state(8);
	let b = $state(9);
	let s = $state('b');
	let f = $state(true);
	let xs = $state([3, 4, 5]);
	let os = $state([{ id: 2, t: 'a' }, { id: 1, t: 'q' }, { id: 4, t: 'x y' }]);
	let o = $state({ id: 2, t: 'cd' });
	let tag = $state('span');
	const steps = [
		() => { a = 3; s = 'x y'; f = false; xs = []; os = [{ id: 9, t: 'n' }, { id: 2, t: 'a' }, { id: 1, t: 'q' }, { id: 4, t: 'x y' }]; tag = 'div'; },
		() => { b = 8; s = 'cd'; xs = [3, 1, 2]; os = [{ id: 9, t: 'x y' }, { id: 1, t: 'cd' }, { id: 4, t: 'q' }, { id: 2, t: 'a' }]; tag = null; },
		() => { b = 7; xs = [3, 7, 1]; os = [{ id: 4, t: 'q' }, { id: 3, t: 'a' }, { id: 5, t: 'cd' }]; o = null; tag = 'section'; },
		() => { a = 7; b = 0; xs = [3, 7]; os = [{ id: 5, t: 'cd' }, { id: 4, t: 'q' }, { id: 3, t: 'a' }, { id: 9, t: 'n' }]; o = { id: 8, t: 'x y' }; tag = null; },
	];
	let step = 0;
</script>

<output><div>[{@html a}]</div></output>
<button onclick={() => steps[step++]()}>next</button>
