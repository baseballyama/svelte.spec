<script>
	let a = $state(1);
	let b = $state(8);
	let s = $state('a');
	let f = $state(true);
	let xs = $state([]);
	let os = $state([{ id: 5, t: 'b' }, { id: 3, t: 'q' }]);
	let o = $state({ id: 3, t: 'b' });
	let tag = $state('svg');
	const steps = [
		() => { a = 7; s = 'b'; f = false; xs = [5, 4, 2, 3, 1]; os = [{ id: 5, t: 'b' }]; tag = 'b'; },
		() => { a = 4; xs = [8, 5, 4, 7]; os = [{ id: 2, t: 'q' }, { id: 3, t: 'b' }, { id: 6, t: 'b' }, { id: 4, t: 'q' }]; tag = 'section'; },
	];
	let step = 0;
</script>

<output><ul>{#each os as { id, t }, i}<li data-id={id}>{t}:{i}</li>{/each}</ul></output>
<button onclick={() => steps[step++]()}>next</button>
