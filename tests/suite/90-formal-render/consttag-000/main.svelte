<script>
	let a = $state(2);
	let b = $state(3);
	let s = $state('a');
	let f = $state(true);
	let xs = $state([4, 5, 3, 1, 2]);
	let os = $state([{ id: 6, t: 'a' }, { id: 3, t: 'cd' }]);
	let o = $state(null);
	let tag = $state(null);
	const steps = [
		() => { a = 4; b = 9; s = 'b'; os = [{ id: 6, t: 'a' }]; o = { id: 2, t: 'x y' }; },
		() => { a = 2; xs = []; os = [{ id: 6, t: 'q' }]; o = { id: 6, t: 'a' }; tag = 'div'; },
		() => { a = 5; b = 3; f = false; xs = [6, 2, 3]; os = [{ id: 6, t: 'a' }, { id: 9, t: 'n' }]; o = null; tag = 'section'; },
	];
	let step = 0;
</script>

<output><ul>{#each xs as x (x)}<li>{d}|{w}</li>{@const { d, w } = { d: x * 2, w: s }}{/each}</ul></output>
<button onclick={() => steps[step++]()}>next</button>
