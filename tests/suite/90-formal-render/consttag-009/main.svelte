<script>
	let a = $state(8);
	let b = $state(8);
	let s = $state('cd');
	let f = $state(true);
	let xs = $state([2]);
	let os = $state([{ id: 2, t: 'q' }, { id: 1, t: 'q' }, { id: 3, t: 'q' }]);
	let o = $state({ id: 7, t: 'a' });
	let tag = $state('section');
	const steps = [
		() => { a = 5; b = 7; xs = [2, 7, 8]; os = [{ id: 1, t: 'q' }, { id: 2, t: 'q' }]; o = { id: 1, t: 'x y' }; tag = 'span'; },
		() => { b = 0; xs = [2, 7]; os = [{ id: 2, t: 'q' }, { id: 1, t: 'b' }]; o = { id: 4, t: 'cd' }; tag = 'div'; },
		() => { a = 8; s = 'b'; f = false; xs = [2, 7, 8]; os = [{ id: 4, t: 'q' }, { id: 1, t: 'cd' }]; o = { id: 6, t: 'x y' }; tag = 'b'; },
		() => { s = 'a'; xs = [8, 7, 2]; os = [{ id: 4, t: 'q' }]; o = { id: 3, t: 'cd' }; tag = 'svg'; },
	];
	let step = 0;
</script>

<output><ul>{#each xs as x}<li>{d}|{w}</li>{@const { d, w } = { d: x * 2, w: 'k' }}{/each}</ul></output>
<button onclick={() => steps[step++]()}>next</button>
