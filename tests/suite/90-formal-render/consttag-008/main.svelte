<script>
	let a = $state(8);
	let b = $state(3);
	let s = $state('x y');
	let f = $state(true);
	let xs = $state([5]);
	let os = $state([{ id: 6, t: 'a' }, { id: 4, t: 'x y' }, { id: 2, t: 'x y' }]);
	let o = $state({ id: 5, t: 'q' });
	let tag = $state(null);
	const steps = [
		() => { s = 'q'; f = false; xs = [5, 7]; os = [{ id: 2, t: 'b' }, { id: 4, t: 'x y' }, { id: 6, t: 'cd' }]; o = null; tag = 'span'; },
		() => { b = 8; s = 'cd'; os = [{ id: 2, t: 'cd' }, { id: 6, t: 'q' }, { id: 3, t: 'q' }]; },
		() => { a = 6; b = 1; tag = null; },
	];
	let step = 0;
</script>

<output><ul>{#each xs as x}<li>{d}|{w}</li>{@const { d, w } = { d: x * 2, w: s + '!' }}{/each}</ul></output>
<button onclick={() => steps[step++]()}>next</button>
