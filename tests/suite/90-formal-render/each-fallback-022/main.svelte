<script>
	let a = $state(5);
	let b = $state(7);
	let s = $state('cd');
	let f = $state(true);
	let xs = $state([]);
	let os = $state([{ id: 1, t: 'a' }, { id: 5, t: 'x y' }, { id: 6, t: 'x y' }]);
	let o = $state({ id: 6, t: 'cd' });
	let tag = $state('span');
	const steps = [
		() => { b = 9; f = false; xs = [6, 5, 4]; os = [{ id: 5, t: 'x y' }, { id: 3, t: 'q' }, { id: 4, t: 'q' }, { id: 6, t: 'q' }, { id: 1, t: 'x y' }]; },
		() => { a = 2; b = 3; s = 'b'; xs = [5, 6]; os = [{ id: 3, t: 'q' }, { id: 4, t: 'a' }, { id: 6, t: 'q' }, { id: 5, t: 'x y' }, { id: 9, t: 'n' }]; o = { id: 4, t: 'a' }; },
		() => { a = 3; s = 'cd'; f = true; xs = []; os = [{ id: 6, t: 'q' }, { id: 5, t: 'x y' }, { id: 4, t: 'a' }, { id: 9, t: 'b' }, { id: 3, t: 'q' }]; },
	];
	let step = 0;
</script>

<output><div>{#each f ? xs : null as x}<i>*</i>{:else}<b>empty</b>{/each}</div></output>
<button onclick={() => steps[step++]()}>next</button>
