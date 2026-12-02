<script>
	let a = $state(9);
	let b = $state(7);
	let s = $state('x y');
	let f = $state(false);
	let xs = $state([3, 5]);
	let os = $state([{ id: 4, t: 'b' }, { id: 6, t: 'b' }]);
	let o = $state(null);
	let tag = $state('span');
	const steps = [
		() => { f = true; xs = [8, 7, 3]; o = { id: 3, t: 'x y' }; tag = 'b'; },
		() => { a = 2; s = 'b'; xs = []; os = [{ id: 9, t: 'n' }, { id: 4, t: 'b' }]; o = null; tag = 'span'; },
		() => { a = 4; s = 'q'; f = false; xs = [7]; os = [{ id: 4, t: 'cd' }, { id: 9, t: 'n' }]; o = { id: 1, t: 'b' }; },
	];
	let step = 0;
</script>

<output><div>{#each xs.length > 2 ? xs : [] as x}<i>*</i>{:else}<b>empty</b>{/each}</div></output>
<button onclick={() => steps[step++]()}>next</button>
