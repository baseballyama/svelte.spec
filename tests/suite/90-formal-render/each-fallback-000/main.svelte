<script>
	let a = $state(5);
	let b = $state(7);
	let s = $state('a');
	let f = $state(false);
	let xs = $state([3]);
	let os = $state([{ id: 6, t: 'a' }, { id: 1, t: 'x y' }, { id: 2, t: 'x y' }, { id: 5, t: 'b' }, { id: 4, t: 'b' }]);
	let o = $state({ id: 9, t: 'cd' });
	let tag = $state('section');
	const steps = [
		() => { b = 3; f = true; os = [{ id: 4, t: 'q' }]; },
		() => { s = 'q'; xs = [5, 3, 6, 2, 4]; os = [{ id: 9, t: 'n' }, { id: 4, t: 'a' }]; },
		() => { a = 4; b = 8; xs = []; os = [{ id: 4, t: 'b' }, { id: 1, t: 'x y' }, { id: 5, t: 'x y' }]; tag = null; },
		() => { b = 9; xs = [2, 5, 3, 6]; os = [{ id: 1, t: 'x y' }, { id: 4, t: 'x y' }]; o = { id: 8, t: 'a' }; tag = 'b'; },
	];
	let step = 0;
</script>

<output><div>{#each f ? xs : null as x}<i>*</i>{:else}<b>empty</b>{/each}</div></output>
<button onclick={() => steps[step++]()}>next</button>
