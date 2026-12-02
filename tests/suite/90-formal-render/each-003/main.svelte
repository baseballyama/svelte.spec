<script>
	let a = $state(7);
	let b = $state(0);
	let s = $state('b');
	let f = $state(true);
	let xs = $state([4, 6]);
	let os = $state([{ id: 3, t: 'cd' }, { id: 1, t: 'b' }, { id: 5, t: 'b' }, { id: 2, t: 'b' }]);
	let o = $state({ id: 3, t: 'b' });
	let tag = $state('svg');
	const steps = [
		() => { b = 2; xs = [6, 7, 4]; o = null; },
		() => { os = [{ id: 3, t: 'cd' }, { id: 1, t: 'b' }]; tag = 'section'; },
	];
	let step = 0;
</script>

<output><ul>{#each os as item, i (item.id)}<li data-id={item.id}>{item.t}:{i}</li>{/each}</ul></output>
<button onclick={() => steps[step++]()}>next</button>
