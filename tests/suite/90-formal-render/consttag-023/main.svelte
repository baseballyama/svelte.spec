<script>
	let a = $state(5);
	let b = $state(7);
	let s = $state('a');
	let f = $state(true);
	let xs = $state([1]);
	let os = $state([{ id: 6, t: 'cd' }, { id: 1, t: 'q' }, { id: 4, t: 'q' }, { id: 3, t: 'a' }, { id: 2, t: 'q' }]);
	let o = $state(null);
	let tag = $state(null);
	const steps = [
		() => { a = 9; b = 3; f = false; xs = [1, 8, 7]; os = [{ id: 2, t: 'q' }]; },
		() => { b = 2; os = [{ id: 2, t: 'q' }, { id: 9, t: 'n' }]; },
	];
	let step = 0;
</script>

<output><ul>{#each xs as x}<li>{d}|{w}</li>{@const { d, w } = { d: x * 2, w: s + '!' }}{/each}</ul></output>
<button onclick={() => steps[step++]()}>next</button>
