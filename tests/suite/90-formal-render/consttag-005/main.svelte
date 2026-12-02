<script>
	let a = $state(3);
	let b = $state(3);
	let s = $state('q');
	let f = $state(true);
	let xs = $state([5, 4, 6, 2, 3]);
	let os = $state([{ id: 2, t: 'cd' }, { id: 3, t: 'x y' }]);
	let o = $state({ id: 4, t: 'x y' });
	let tag = $state('svg');
	const steps = [
		() => { s = 'b'; xs = [8, 5, 7]; os = []; o = { id: 2, t: 'x y' }; },
		() => { a = 7; xs = [8, 7, 5]; o = { id: 2, t: 'q' }; },
		() => { a = 9; b = 7; xs = [7, 8, 5]; os = [{ id: 3, t: 'x y' }, { id: 6, t: 'b' }, { id: 2, t: 'x y' }, { id: 4, t: 'a' }]; },
	];
	let step = 0;
</script>

<output><ul>{#each xs as x (x)}<li>{d}|{w}</li>{@const { d, w } = { d: x * 2, w: b > 4 ? 'big' : 'small' }}{/each}</ul></output>
<button onclick={() => steps[step++]()}>next</button>
