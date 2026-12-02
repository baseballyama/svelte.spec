<script>
	let a = $state(5);
	let b = $state(1);
	let s = $state('q');
	let f = $state(false);
	let xs = $state([4, 5, 1, 3]);
	let os = $state([{ id: 4, t: 'q' }, { id: 1, t: 'q' }, { id: 3, t: 'a' }, { id: 2, t: 'a' }]);
	let o = $state({ id: 5, t: 'cd' });
	let tag = $state(null);
	const steps = [
		() => { a = 9; xs = [5, 1, 4, 7, 8]; },
		() => { a = 7; s = 'b'; f = true; xs = [1, 4, 8, 7, 5]; os = [{ id: 1, t: 'q' }, { id: 3, t: 'a' }, { id: 2, t: 'a' }, { id: 4, t: 'cd' }]; o = { id: 2, t: 'b' }; },
	];
	let step = 0;
</script>

<output><ul>{#each xs as x}<li>{d}|{w}</li>{@const { d, w } = { d: x * 2, w: s }}{/each}</ul></output>
<button onclick={() => steps[step++]()}>next</button>
