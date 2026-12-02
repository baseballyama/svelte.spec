<script>
	let a = $state(2);
	let b = $state(4);
	let s = $state('cd');
	let f = $state(false);
	let xs = $state([2, 1, 5, 4]);
	let os = $state([{ id: 1, t: 'x y' }, { id: 6, t: 'x y' }, { id: 4, t: 'b' }]);
	let o = $state({ id: 3, t: 'a' });
	let tag = $state('b');
	const steps = [
		() => { a = 3; xs = [3, 5, 4, 2, 6]; os = [{ id: 6, t: 'a' }, { id: 1, t: 'x y' }]; tag = 'span'; },
		() => { a = 4; b = 3; s = 'a'; os = [{ id: 2, t: 'cd' }]; tag = 'div'; },
	];
	let step = 0;
</script>

<output><ul>{#each xs as x}<li>{d}|{w}</li>{@const { d, w } = { d: x * 2, w: 'k' }}{/each}</ul></output>
<button onclick={() => steps[step++]()}>next</button>
