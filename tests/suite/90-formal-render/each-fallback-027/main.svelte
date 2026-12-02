<script>
	let a = $state(4);
	let b = $state(4);
	let s = $state('x y');
	let f = $state(false);
	let xs = $state([]);
	let os = $state([]);
	let o = $state({ id: 2, t: 'cd' });
	let tag = $state('section');
	const steps = [
		() => { s = 'cd'; f = true; xs = [1]; o = { id: 1, t: 'x y' }; tag = 'b'; },
		() => { a = 3; xs = [7, 1, 8]; o = { id: 1, t: 'cd' }; },
		() => { a = 0; b = 7; s = 'x y'; f = false; xs = [1, 8, 7]; },
		() => { b = 0; xs = [8, 1, 7]; os = [{ id: 6, t: 'x y' }, { id: 2, t: 'x y' }, { id: 1, t: 'cd' }, { id: 5, t: 'x y' }, { id: 3, t: 'x y' }]; o = { id: 6, t: 'a' }; tag = null; },
	];
	let step = 0;
</script>

<output><div>{#each xs.length > 2 ? xs : [] as x}<i>*</i>{:else}<b>empty</b>{/each}</div></output>
<button onclick={() => steps[step++]()}>next</button>
