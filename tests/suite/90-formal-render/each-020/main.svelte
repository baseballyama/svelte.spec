<script>
	let a = $state(1);
	let b = $state(2);
	let s = $state('cd');
	let f = $state(false);
	let xs = $state([1]);
	let os = $state([{ id: 2, t: 'b' }, { id: 5, t: 'b' }, { id: 1, t: 'q' }]);
	let o = $state({ id: 1, t: 'x y' });
	let tag = $state('div');
	const steps = [
		() => { b = 3; f = true; xs = [1, 7]; os = [{ id: 2, t: 'b' }, { id: 9, t: 'n' }, { id: 5, t: 'b' }]; o = { id: 7, t: 'a' }; },
		() => { b = 2; xs = [7, 1]; tag = 'b'; },
	];
	let step = 0;
</script>

<output><ul>{#each xs as x, i}<li>{x}:{i}</li>{/each}</ul></output>
<button onclick={() => steps[step++]()}>next</button>
