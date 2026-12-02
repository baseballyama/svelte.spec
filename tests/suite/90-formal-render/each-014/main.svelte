<script>
	let a = $state(6);
	let b = $state(4);
	let s = $state('a');
	let f = $state(true);
	let xs = $state([6, 1, 2, 5, 3]);
	let os = $state([]);
	let o = $state({ id: 6, t: 'x y' });
	let tag = $state('section');
	const steps = [
		() => { b = 8; s = 'q'; xs = [3, 1, 6, 2, 4]; os = [{ id: 1, t: 'q' }, { id: 6, t: 'a' }, { id: 5, t: 'cd' }]; },
		() => { b = 6; s = 'a'; os = [{ id: 1, t: 'q' }, { id: 5, t: 'cd' }, { id: 9, t: 'n' }, { id: 6, t: 'a' }]; tag = null; },
		() => { a = 9; b = 1; s = 'cd'; f = false; xs = [1, 5]; os = [{ id: 5, t: 'cd' }, { id: 1, t: 'q' }, { id: 9, t: 'n' }]; o = { id: 6, t: 'cd' }; },
	];
	let step = 0;
</script>

<output><ul>{#each os as { id, t }, i (id)}<li data-id={id}>{t}:{i}</li>{/each}</ul></output>
<button onclick={() => steps[step++]()}>next</button>
