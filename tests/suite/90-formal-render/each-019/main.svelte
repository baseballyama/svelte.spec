<script>
	let a = $state(3);
	let b = $state(7);
	let s = $state('x y');
	let f = $state(false);
	let xs = $state([6, 5, 3]);
	let os = $state([{ id: 5, t: 'a' }, { id: 2, t: 'q' }, { id: 1, t: 'b' }]);
	let o = $state({ id: 6, t: 'b' });
	let tag = $state('svg');
	const steps = [
		() => { a = 8; b = 0; xs = [6, 5]; os = [{ id: 4, t: 'a' }, { id: 1, t: 'a' }, { id: 3, t: 'cd' }]; o = { id: 3, t: 'cd' }; tag = 'div'; },
		() => { s = 'q'; xs = [8, 7, 6]; os = [{ id: 6, t: 'cd' }]; o = { id: 5, t: 'cd' }; },
	];
	let step = 0;
</script>

<output><ul>{#each xs as x, i (x)}<li>{x}:{i}</li>{:else}<li>none</li>{/each}</ul></output>
<button onclick={() => steps[step++]()}>next</button>
