<script>
	let a = $state(7);
	let b = $state(4);
	let s = $state('b');
	let f = $state(true);
	let xs = $state([2, 5, 6, 1]);
	let os = $state([{ id: 5, t: 'cd' }, { id: 2, t: 'b' }, { id: 1, t: 'cd' }, { id: 4, t: 'cd' }, { id: 3, t: 'cd' }]);
	let o = $state({ id: 8, t: 'cd' });
	let tag = $state(null);
	const steps = [
		() => { a = 4; s = 'cd'; xs = [6, 4]; os = [{ id: 1, t: 'q' }, { id: 6, t: 'x y' }, { id: 2, t: 'cd' }, { id: 5, t: 'x y' }, { id: 3, t: 'q' }]; o = { id: 2, t: 'q' }; },
		() => { xs = [6, 7]; os = [{ id: 6, t: 'cd' }, { id: 2, t: 'x y' }, { id: 9, t: 'n' }, { id: 1, t: 'b' }, { id: 3, t: 'q' }, { id: 5, t: 'a' }]; o = { id: 6, t: 'cd' }; },
		() => { a = 2; b = 8; os = [{ id: 6, t: 'cd' }]; o = { id: 8, t: 'a' }; },
		() => { a = 3; xs = [6]; os = [{ id: 6, t: 'q' }, { id: 3, t: 'q' }]; o = null; },
	];
	let step = 0;
</script>

<output><ul>{#each xs as x (x)}<li>{d}|{w}</li>{@const { d, w } = { d: x * 2, w: s + '!' }}{/each}</ul></output>
<button onclick={() => steps[step++]()}>next</button>
