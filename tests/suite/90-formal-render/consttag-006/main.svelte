<script>
	let a = $state(5);
	let b = $state(6);
	let s = $state('b');
	let f = $state(false);
	let xs = $state([2, 1]);
	let os = $state([{ id: 5, t: 'cd' }, { id: 1, t: 'a' }, { id: 6, t: 'a' }]);
	let o = $state({ id: 9, t: 'a' });
	let tag = $state('div');
	const steps = [
		() => { b = 3; xs = [2, 7]; os = [{ id: 5, t: 'a' }, { id: 9, t: 'n' }, { id: 1, t: 'q' }]; o = null; },
		() => { s = 'x y'; os = [{ id: 9, t: 'n' }, { id: 5, t: 'q' }]; tag = null; },
		() => { a = 1; xs = [7, 2]; os = [{ id: 2, t: 'cd' }]; o = { id: 3, t: 'q' }; },
		() => { b = 6; s = 'cd'; xs = []; o = { id: 3, t: 'b' }; },
	];
	let step = 0;
</script>

<output><ul>{#each xs as x}<li>{d}|{w}</li>{@const { d, w } = { d: x * 2, w: a % 3 > 4 ? 'big' : 'small' }}{/each}</ul></output>
<button onclick={() => steps[step++]()}>next</button>
