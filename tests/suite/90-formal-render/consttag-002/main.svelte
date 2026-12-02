<script>
	let a = $state(7);
	let b = $state(3);
	let s = $state('cd');
	let f = $state(false);
	let xs = $state([5, 6, 1, 2]);
	let os = $state([{ id: 3, t: 'q' }, { id: 6, t: 'a' }, { id: 4, t: 'cd' }]);
	let o = $state(null);
	let tag = $state(null);
	const steps = [
		() => { b = 4; xs = [5, 1, 7, 8, 6]; os = []; },
		() => { s = 'x y'; os = [{ id: 5, t: 'b' }, { id: 1, t: 'a' }]; o = { id: 3, t: 'a' }; },
	];
	let step = 0;
</script>

<output><ul>{#each xs as x (x)}<li>{d}|{w}</li>{@const { d, w } = { d: x * 2, w: b + 1 > 4 ? 'big' : 'small' }}{/each}</ul></output>
<button onclick={() => steps[step++]()}>next</button>
