<script>
	let a = $state(0);
	let b = $state(6);
	let s = $state('b');
	let f = $state(true);
	let xs = $state([]);
	let os = $state([{ id: 1, t: 'cd' }]);
	let o = $state({ id: 1, t: 'q' });
	let tag = $state('svg');
	const steps = [
		() => { a = 5; b = 0; s = 'cd'; os = [{ id: 9, t: 'n' }, { id: 1, t: 'q' }]; tag = null; },
		() => { a = 4; s = 'a'; xs = [4, 3, 6]; os = [{ id: 1, t: 'q' }, { id: 9, t: 'q' }]; },
		() => { a = 8; s = 'b'; f = false; os = [{ id: 9, t: 'q' }, { id: 1, t: 'q' }]; o = null; },
	];
	let step = 0;
</script>

<output><ul>{#each xs as x (x)}<li>{d}|{w}</li>{@const { d, w } = { d: x * 2, w: s + '!' }}{/each}</ul></output>
<button onclick={() => steps[step++]()}>next</button>
