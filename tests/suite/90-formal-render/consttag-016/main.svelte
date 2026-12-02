<script>
	let a = $state(2);
	let b = $state(9);
	let s = $state('b');
	let f = $state(true);
	let xs = $state([]);
	let os = $state([{ id: 3, t: 'b' }, { id: 1, t: 'cd' }, { id: 6, t: 'cd' }, { id: 2, t: 'cd' }]);
	let o = $state(null);
	let tag = $state('section');
	const steps = [
		() => { a = 6; os = [{ id: 9, t: 'n' }, { id: 3, t: 'b' }]; },
		() => { a = 8; b = 2; xs = [5, 6, 4, 1, 3]; os = []; tag = 'div'; },
		() => { b = 9; s = 'q'; f = false; xs = [7, 8, 5]; tag = null; },
	];
	let step = 0;
</script>

<output><ul>{#each xs as x}<li>{d}|{w}</li>{@const { d, w } = { d: x * 2, w: b * 2 > 4 ? 'big' : 'small' }}{/each}</ul></output>
<button onclick={() => steps[step++]()}>next</button>
