<script>
	let a = $state(7);
	let b = $state(3);
	let s = $state('x y');
	let f = $state(false);
	let xs = $state([6]);
	let os = $state([{ id: 6, t: 'cd' }, { id: 4, t: 'cd' }, { id: 3, t: 'x y' }]);
	let o = $state({ id: 7, t: 'cd' });
	let tag = $state('section');
	const steps = [
		() => { a = 1; xs = [6, 8, 7]; os = [{ id: 6, t: 'q' }, { id: 9, t: 'n' }]; tag = 'span'; },
		() => { a = 8; s = 'cd'; os = [{ id: 6, t: 'q' }]; o = { id: 8, t: 'a' }; },
		() => { s = 'q'; f = true; xs = [8, 7, 6]; os = [{ id: 3, t: 'cd' }, { id: 2, t: 'x y' }, { id: 6, t: 'cd' }]; o = { id: 2, t: 'a' }; },
		() => { b = 2; s = 'a'; xs = [6, 4, 1, 5]; os = [{ id: 2, t: 'cd' }, { id: 3, t: 'cd' }, { id: 6, t: 'cd' }, { id: 9, t: 'n' }]; o = { id: 9, t: 'q' }; },
	];
	let step = 0;
</script>

<output><ul>{#each xs as x, i}<li>{x}:{i}</li>{/each}</ul></output>
<button onclick={() => steps[step++]()}>next</button>
