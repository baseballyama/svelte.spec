<script>
	let a = $state(6);
	let b = $state(6);
	let s = $state('x y');
	let f = $state(false);
	let xs = $state([3, 6, 4]);
	let os = $state([{ id: 1, t: 'b' }, { id: 3, t: 'x y' }, { id: 6, t: 'cd' }, { id: 5, t: 'cd' }]);
	let o = $state({ id: 6, t: 'x y' });
	let tag = $state('svg');
	const steps = [
		() => { b = 3; f = true; xs = []; },
		() => { b = 5; f = false; xs = [5, 1, 3, 4, 2]; os = [{ id: 1, t: 'b' }, { id: 3, t: 'x y' }]; o = null; },
	];
	let step = 0;
</script>

<output><ul>{#each xs as x, i (x)}<li>{x}:{i}</li>{/each}</ul></output>
<button onclick={() => steps[step++]()}>next</button>
