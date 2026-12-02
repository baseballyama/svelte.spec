<script>
	let a = $state(8);
	let b = $state(2);
	let s = $state('a');
	let f = $state(false);
	let xs = $state([5, 6]);
	let os = $state([]);
	let o = $state({ id: 8, t: 'q' });
	let tag = $state('div');
	const steps = [
		() => { a = 0; b = 1; s = 'x y'; xs = []; os = [{ id: 6, t: 'b' }, { id: 2, t: 'cd' }, { id: 4, t: 'q' }]; o = null; },
		() => { s = 'a'; f = true; xs = [6]; os = [{ id: 6, t: 'b' }, { id: 2, t: 'q' }, { id: 4, t: 'b' }]; o = { id: 9, t: 'cd' }; tag = 'svg'; },
	];
	let step = 0;
</script>

<output><ul>{#each xs as x}<li>{d}|{w}</li>{@const { d, w } = { d: x * 2, w: 'z' }}{/each}</ul></output>
<button onclick={() => steps[step++]()}>next</button>
