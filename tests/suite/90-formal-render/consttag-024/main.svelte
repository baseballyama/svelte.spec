<script>
	let a = $state(4);
	let b = $state(9);
	let s = $state('cd');
	let f = $state(true);
	let xs = $state([5, 3, 6, 4]);
	let os = $state([]);
	let o = $state({ id: 7, t: 'x y' });
	let tag = $state('b');
	const steps = [
		() => { s = 'b'; os = [{ id: 3, t: 'x y' }, { id: 5, t: 'x y' }, { id: 2, t: 'cd' }]; },
		() => { a = 0; xs = [5, 7]; os = [{ id: 5, t: 'q' }, { id: 2, t: 'cd' }, { id: 3, t: 'q' }, { id: 9, t: 'n' }]; o = { id: 6, t: 'b' }; },
		() => { b = 0; xs = [5]; os = [{ id: 3, t: 'x y' }]; tag = 'div'; },
	];
	let step = 0;
</script>

<output><ul>{#each xs as x (x)}<li>{d}|{w}</li>{@const { d, w } = { d: x * 2, w: b > 4 ? 'big' : 'small' }}{/each}</ul></output>
<button onclick={() => steps[step++]()}>next</button>
