<script>
	let a = $state(9);
	let b = $state(5);
	let s = $state('cd');
	let f = $state(true);
	let xs = $state([]);
	let os = $state([]);
	let o = $state({ id: 3, t: 'cd' });
	let tag = $state(null);
	const steps = [
		() => { a = 2; xs = [1, 2, 6, 3, 4]; os = [{ id: 3, t: 'a' }, { id: 2, t: 'q' }, { id: 1, t: 'a' }, { id: 5, t: 'q' }, { id: 4, t: 'q' }]; tag = 'div'; },
		() => { b = 9; f = false; xs = [2, 1, 7]; os = [{ id: 3, t: 'a' }]; o = { id: 4, t: 'q' }; },
		() => { a = 8; b = 2; xs = [2]; os = [{ id: 3, t: 'a' }, { id: 9, t: 'n' }]; o = { id: 7, t: 'cd' }; },
		() => { a = 1; s = 'q'; os = [{ id: 9, t: 'cd' }, { id: 3, t: 'a' }]; tag = 'section'; },
	];
	let step = 0;
</script>

<output><ul>{#each xs as x (x)}<li>{d}|{w}</li>{@const { d, w } = { d: x * 2, w: s }}{/each}</ul></output>
<button onclick={() => steps[step++]()}>next</button>
