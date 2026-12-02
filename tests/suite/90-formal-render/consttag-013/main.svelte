<script>
	let a = $state(7);
	let b = $state(7);
	let s = $state('q');
	let f = $state(false);
	let xs = $state([2, 4, 3, 6]);
	let os = $state([{ id: 1, t: 'q' }, { id: 5, t: 'q' }, { id: 6, t: 'b' }, { id: 2, t: 'cd' }]);
	let o = $state({ id: 3, t: 'a' });
	let tag = $state('b');
	const steps = [
		() => { a = 2; s = 'x y'; xs = [2, 7, 4]; o = null; tag = null; },
		() => { b = 6; f = true; xs = [7, 2, 8]; os = [{ id: 6, t: 'x y' }, { id: 2, t: 'cd' }]; },
		() => { a = 4; b = 9; xs = [7, 8]; os = [{ id: 6, t: 'b' }, { id: 2, t: 'cd' }]; tag = 'div'; },
		() => { b = 1; s = 'cd'; f = false; os = [{ id: 2, t: 'cd' }, { id: 6, t: 'b' }]; tag = 'section'; },
	];
	let step = 0;
</script>

<output><ul>{#each xs as x}<li>{d}|{w}</li>{@const { d, w } = { d: x * 2, w: 'z' }}{/each}</ul></output>
<button onclick={() => steps[step++]()}>next</button>
