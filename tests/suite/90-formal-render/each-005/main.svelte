<script>
	let a = $state(5);
	let b = $state(4);
	let s = $state('q');
	let f = $state(true);
	let xs = $state([4, 3]);
	let os = $state([{ id: 4, t: 'a' }, { id: 2, t: 'x y' }, { id: 3, t: 'cd' }, { id: 1, t: 'cd' }, { id: 6, t: 'x y' }]);
	let o = $state({ id: 9, t: 'q' });
	let tag = $state('svg');
	const steps = [
		() => { a = 1; b = 7; s = 'cd'; xs = [8, 3, 4, 7]; o = { id: 7, t: 'a' }; },
		() => { a = 8; xs = [1, 6, 2]; os = [{ id: 4, t: 'q' }, { id: 3, t: 'a' }, { id: 2, t: 'q' }, { id: 9, t: 'n' }, { id: 1, t: 'cd' }]; },
		() => { a = 6; xs = [3, 1, 4, 5]; os = [{ id: 4, t: 'q' }, { id: 9, t: 'n' }, { id: 2, t: 'q' }, { id: 3, t: 'a' }]; o = { id: 5, t: 'q' }; tag = 'div'; },
		() => { os = [{ id: 4, t: 'cd' }, { id: 2, t: 'cd' }, { id: 9, t: 'n' }]; o = null; tag = 'section'; },
	];
	let step = 0;
</script>

<output><ul>{#each xs as x, i (x)}<li>{x}:{i}</li><em>e</em>{f}{:else}<li>none</li>{/each}</ul></output>
<button onclick={() => steps[step++]()}>next</button>
