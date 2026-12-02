<script>
	let a = $state(1);
	let b = $state(0);
	let s = $state('a');
	let f = $state(false);
	let xs = $state([5, 1, 2]);
	let os = $state([{ id: 2, t: 'a' }, { id: 6, t: 'x y' }, { id: 5, t: 'x y' }]);
	let o = $state({ id: 2, t: 'x y' });
	let tag = $state('span');
	const steps = [
		() => { f = true; xs = [2, 7, 5, 1]; os = [{ id: 9, t: 'n' }, { id: 6, t: 'b' }, { id: 2, t: 'a' }, { id: 5, t: 'b' }]; o = { id: 2, t: 'cd' }; tag = 'div'; },
		() => { xs = [2, 3, 1, 6, 4]; os = [{ id: 6, t: 'cd' }, { id: 2, t: 'a' }, { id: 5, t: 'q' }, { id: 9, t: 'x y' }]; },
	];
	let step = 0;
</script>

<output><ul>{#each xs as x}<li>{d}|{w}</li>{@const { d, w } = { d: x * 2, w: s }}{/each}</ul></output>
<button onclick={() => steps[step++]()}>next</button>
