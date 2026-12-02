<script>
	let a = $state(0);
	let b = $state(6);
	let s = $state('q');
	let f = $state(false);
	let xs = $state([1, 5, 2]);
	let os = $state([{ id: 3, t: 'b' }, { id: 1, t: 'b' }, { id: 2, t: 'b' }, { id: 6, t: 'q' }, { id: 5, t: 'b' }]);
	let o = $state({ id: 9, t: 'a' });
	let tag = $state('div');
	const steps = [
		() => { b = 4; s = 'x y'; xs = [1, 5]; os = [{ id: 3, t: 'q' }, { id: 4, t: 'a' }, { id: 5, t: 'q' }, { id: 2, t: 'b' }]; o = { id: 6, t: 'q' }; },
		() => { b = 3; xs = [1]; os = [{ id: 9, t: 'n' }, { id: 4, t: 'a' }, { id: 3, t: 'q' }]; o = { id: 9, t: 'x y' }; },
		() => { s = 'cd'; xs = [1, 7]; os = [{ id: 9, t: 'cd' }]; o = { id: 2, t: 'x y' }; },
	];
	let step = 0;
</script>

<output><ul>{#each xs as x (x)}<li>{d}|{w}</li>{@const { d, w } = { d: x * 2, w: s + '!' }}{/each}</ul></output>
<button onclick={() => steps[step++]()}>next</button>
