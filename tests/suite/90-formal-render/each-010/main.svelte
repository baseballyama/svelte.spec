<script>
	let a = $state(9);
	let b = $state(3);
	let s = $state('q');
	let f = $state(false);
	let xs = $state([]);
	let os = $state([{ id: 1, t: 'q' }, { id: 6, t: 'q' }, { id: 5, t: 'q' }, { id: 3, t: 'cd' }, { id: 4, t: 'cd' }]);
	let o = $state({ id: 3, t: 'b' });
	let tag = $state('div');
	const steps = [
		() => { a = 0; b = 8; xs = [6, 5]; os = [{ id: 1, t: 'x y' }, { id: 4, t: 'x y' }, { id: 2, t: 'q' }]; },
		() => { a = 4; b = 5; os = [{ id: 4, t: 'x y' }, { id: 1, t: 'x y' }]; },
	];
	let step = 0;
</script>

<output><ul>{#each os as item, i (item.id)}<li data-id={item.id}>{item.t}:{i}</li>{/each}</ul></output>
<button onclick={() => steps[step++]()}>next</button>
