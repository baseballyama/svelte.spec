<script>
	let a = $state(9);
	let b = $state(4);
	let s = $state('a');
	let f = $state(false);
	let xs = $state([4, 3, 1]);
	let os = $state([{ id: 5, t: 'cd' }, { id: 4, t: 'cd' }]);
	let o = $state({ id: 7, t: 'cd' });
	let tag = $state('span');
	const steps = [
		() => { a = 8; b = 2; s = 'x y'; xs = []; os = [{ id: 5, t: 'cd' }]; },
		() => { a = 6; xs = [2, 3, 4, 5]; os = [{ id: 9, t: 'n' }, { id: 5, t: 'b' }]; tag = null; },
		() => { b = 4; s = 'cd'; xs = [7, 8, 3, 5, 2, 4]; os = [{ id: 9, t: 'q' }]; o = { id: 2, t: 'x y' }; tag = 'b'; },
	];
	let step = 0;
</script>

<output><div>{#each xs.length > 2 ? xs : [] as x}<i>*</i>{:else}<b>empty</b>{/each}</div></output>
<button onclick={() => steps[step++]()}>next</button>
