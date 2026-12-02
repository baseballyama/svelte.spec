<script>
	let a = $state(9);
	let b = $state(2);
	let s = $state('q');
	let f = $state(true);
	let xs = $state([]);
	let os = $state([{ id: 5, t: 'a' }, { id: 3, t: 'q' }, { id: 4, t: 'a' }, { id: 2, t: 'cd' }, { id: 6, t: 'q' }]);
	let o = $state({ id: 9, t: 'q' });
	let tag = $state('svg');
	const steps = [
		() => { b = 8; os = [{ id: 4, t: 'cd' }, { id: 5, t: 'x y' }, { id: 3, t: 'q' }]; o = { id: 8, t: 'cd' }; },
		() => { a = 1; os = [{ id: 3, t: 'x y' }, { id: 2, t: 'x y' }, { id: 5, t: 'b' }]; tag = 'span'; },
	];
	let step = 0;
</script>

<output><ul>{#each xs as x (x)}<li>{d}|{w}</li>{@const { d, w } = { d: x * 2, w: s + '!' }}{/each}</ul></output>
<button onclick={() => steps[step++]()}>next</button>
