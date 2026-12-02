<script>
	let a = $state(8);
	let b = $state(7);
	let s = $state('x y');
	let f = $state(true);
	let xs = $state([]);
	let os = $state([{ id: 2, t: 'q' }, { id: 3, t: 'b' }, { id: 5, t: 'x y' }, { id: 1, t: 'q' }, { id: 6, t: 'b' }]);
	let o = $state({ id: 5, t: 'cd' });
	let tag = $state('span');
	const steps = [
		() => { a = 2; xs = [3, 1, 4, 5]; o = null; },
		() => { s = 'a'; f = false; xs = [6, 3, 5, 2]; os = [{ id: 2, t: 'b' }]; },
		() => { f = true; xs = [8, 5, 3, 7, 6]; os = [{ id: 2, t: 'cd' }]; },
		() => { a = 3; b = 2; f = false; xs = [8, 5, 3]; },
	];
	let step = 0;
</script>

<output><div>{#each xs as x}<i>*</i>{:else}<b>empty</b>{/each}</div></output>
<button onclick={() => steps[step++]()}>next</button>
