<script>
	let a = $state(4);
	let b = $state(6);
	let s = $state('a');
	let f = $state(false);
	let xs = $state([6, 4, 1, 3, 5]);
	let os = $state([{ id: 6, t: 'x y' }, { id: 1, t: 'q' }]);
	let o = $state({ id: 9, t: 'cd' });
	let tag = $state('section');
	const steps = [
		() => { b = 7; xs = [6, 4, 7]; os = [{ id: 6, t: 'b' }]; o = { id: 2, t: 'cd' }; },
		() => { b = 0; xs = []; os = []; o = null; },
		() => { b = 4; xs = [7, 6]; os = [{ id: 6, t: 'q' }]; o = { id: 8, t: 'a' }; tag = 'svg'; },
		() => { s = 'q'; f = true; xs = [7, 8]; os = [{ id: 6, t: 'q' }, { id: 9, t: 'n' }]; o = null; },
	];
	let step = 0;
</script>

<output><div>{#each xs.length > 2 ? xs : []}<i>*</i>{:else}<b>empty</b>{/each}</div></output>
<button onclick={() => steps[step++]()}>next</button>
