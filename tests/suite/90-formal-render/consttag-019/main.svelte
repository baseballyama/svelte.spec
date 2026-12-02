<script>
	let a = $state(3);
	let b = $state(8);
	let s = $state('cd');
	let f = $state(true);
	let xs = $state([3, 5, 6, 1, 4]);
	let os = $state([{ id: 5, t: 'b' }, { id: 2, t: 'q' }, { id: 3, t: 'q' }, { id: 4, t: 'a' }, { id: 1, t: 'cd' }]);
	let o = $state({ id: 6, t: 'b' });
	let tag = $state('span');
	const steps = [
		() => { a = 5; os = [{ id: 3, t: 'q' }, { id: 4, t: 'a' }, { id: 1, t: 'b' }, { id: 2, t: 'q' }, { id: 5, t: 'q' }]; o = { id: 9, t: 'a' }; },
		() => { a = 1; b = 3; s = 'q'; xs = [7, 5, 3, 1, 6, 8, 4]; os = [{ id: 2, t: 'q' }, { id: 1, t: 'a' }, { id: 4, t: 'a' }, { id: 9, t: 'n' }, { id: 3, t: 'x y' }]; o = null; },
	];
	let step = 0;
</script>

<output><ul>{#each xs as x (x)}<li>{d}|{w}</li>{@const { d, w } = { d: x * 2, w: s }}{/each}</ul></output>
<button onclick={() => steps[step++]()}>next</button>
