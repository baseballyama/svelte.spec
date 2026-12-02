<script>
	let a = $state(7);
	let b = $state(0);
	let s = $state('q');
	let f = $state(true);
	let xs = $state([]);
	let os = $state([{ id: 5, t: 'x y' }, { id: 3, t: 'q' }, { id: 1, t: 'x y' }, { id: 2, t: 'x y' }]);
	let o = $state({ id: 6, t: 'cd' });
	let tag = $state('span');
	const steps = [
		() => { b = 2; s = 'b'; o = null; },
		() => { xs = [4, 2]; os = [{ id: 5, t: 'x y' }, { id: 9, t: 'n' }]; tag = 'section'; },
	];
	let step = 0;
</script>

<output><ul>{#each xs as x, i}<li>{x}:{i}</li>{/each}</ul></output>
<button onclick={() => steps[step++]()}>next</button>
