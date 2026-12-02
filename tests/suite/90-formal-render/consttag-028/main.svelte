<script>
	let a = $state(1);
	let b = $state(0);
	let s = $state('x y');
	let f = $state(true);
	let xs = $state([4]);
	let os = $state([{ id: 4, t: 'b' }, { id: 2, t: 'q' }]);
	let o = $state({ id: 9, t: 'x y' });
	let tag = $state('section');
	const steps = [
		() => { a = 3; b = 4; s = 'b'; xs = []; os = [{ id: 9, t: 'n' }, { id: 4, t: 'q' }]; },
		() => { o = null; },
	];
	let step = 0;
</script>

<output><ul>{#each xs as x (x)}<li>{d}|{w}</li>{@const { d, w } = { d: x * 2, w: 'z' }}{/each}</ul></output>
<button onclick={() => steps[step++]()}>next</button>
