<script>
	let a = $state(1);
	let b = $state(0);
	let s = $state('cd');
	let f = $state(true);
	let xs = $state([]);
	let os = $state([{ id: 3, t: 'a' }, { id: 4, t: 'cd' }, { id: 1, t: 'x y' }, { id: 2, t: 'cd' }]);
	let o = $state({ id: 2, t: 'q' });
	let tag = $state('b');
	const steps = [
		() => { a = 4; s = 'b'; f = false; xs = [6, 2, 3, 4]; },
		() => { b = 4; s = 'cd'; xs = [6, 4, 2, 3, 7]; os = [{ id: 9, t: 'n' }, { id: 3, t: 'a' }, { id: 4, t: 'cd' }]; o = { id: 4, t: 'q' }; tag = 'div'; },
	];
	let step = 0;
</script>

<output><ul>{#each xs as x (x)}<li>{d}|{w}</li>{@const { d, w } = { d: x * 2, w: b > 4 ? 'big' : 'small' }}{/each}</ul></output>
<button onclick={() => steps[step++]()}>next</button>
