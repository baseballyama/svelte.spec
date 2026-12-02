<script>
	let a = $state(2);
	let b = $state(1);
	let s = $state('b');
	let f = $state(true);
	let xs = $state([4]);
	let os = $state([{ id: 3, t: 'x y' }]);
	let o = $state({ id: 2, t: 'a' });
	let tag = $state('b');
	const steps = [
		() => { a = 9; b = 8; s = 'cd'; os = []; o = null; },
		() => { a = 6; os = [{ id: 6, t: 'cd' }, { id: 1, t: 'b' }, { id: 4, t: 'b' }, { id: 5, t: 'b' }]; tag = null; },
	];
	let step = 0;
</script>

<output><ul>{#each xs as x (x)}<li>{d}|{w}</li>{@const { d, w } = { d: x * 2, w: 'z' }}{/each}</ul></output>
<button onclick={() => steps[step++]()}>next</button>
