<script>
	let a = $state(6);
	let b = $state(9);
	let s = $state('x y');
	let f = $state(false);
	let xs = $state([4, 6, 3, 1]);
	let os = $state([]);
	let o = $state({ id: 7, t: 'a' });
	let tag = $state(null);
	const steps = [
		() => { a = 3; s = 'q'; f = true; xs = [4]; o = { id: 7, t: 'x y' }; tag = 'svg'; },
		() => { xs = [8, 4, 7]; os = [{ id: 4, t: 'a' }, { id: 2, t: 'cd' }]; tag = 'span'; },
		() => { s = 'cd'; f = false; xs = [7, 8, 4]; os = [{ id: 6, t: 'cd' }, { id: 4, t: 'q' }, { id: 5, t: 'a' }, { id: 3, t: 'cd' }]; o = null; tag = 'div'; },
	];
	let step = 0;
</script>

<output><ul>{#each xs as x (x)}<li>{d}|{w}</li>{@const { d, w } = { d: x * 2, w: s + '!' }}{/each}</ul></output>
<button onclick={() => steps[step++]()}>next</button>
