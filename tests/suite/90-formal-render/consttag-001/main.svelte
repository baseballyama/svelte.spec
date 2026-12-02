<script>
	let a = $state(1);
	let b = $state(2);
	let s = $state('a');
	let f = $state(false);
	let xs = $state([5]);
	let os = $state([{ id: 4, t: 'a' }]);
	let o = $state(null);
	let tag = $state('section');
	const steps = [
		() => { a = 5; b = 9; s = 'b'; os = [{ id: 4, t: 'q' }, { id: 9, t: 'n' }]; },
		() => { a = 6; b = 0; s = 'q'; f = true; os = [{ id: 9, t: 'n' }, { id: 4, t: 'x y' }]; tag = 'b'; },
		() => { b = 2; xs = [5, 7]; os = [{ id: 9, t: 'n' }]; },
		() => { a = 9; f = false; xs = [7, 5]; tag = 'svg'; },
	];
	let step = 0;
</script>

<output><ul>{#each xs as x}<li>{d}|{w}</li>{@const { d, w } = { d: x * 2, w: s + '!' }}{/each}</ul></output>
<button onclick={() => steps[step++]()}>next</button>
