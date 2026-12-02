<script>
	let a = $state(4);
	let b = $state(6);
	let s = $state('a');
	let f = $state(true);
	let xs = $state([6, 3, 2]);
	let os = $state([{ id: 4, t: 'cd' }, { id: 6, t: 'cd' }, { id: 1, t: 'a' }]);
	let o = $state(null);
	let tag = $state('section');
	const steps = [
		() => { a = 9; b = 4; f = false; xs = [6, 7]; os = [{ id: 1, t: 'a' }, { id: 6, t: 'b' }, { id: 4, t: 'cd' }]; },
		() => { a = 7; os = [{ id: 6, t: 'b' }, { id: 1, t: 'a' }]; },
	];
	let step = 0;
</script>

<output><ul>{#each xs as x}<li>{d}|{w}</li>{@const { d, w } = { d: x * 2, w: a % 3 > 4 ? 'big' : 'small' }}{/each}</ul></output>
<button onclick={() => steps[step++]()}>next</button>
