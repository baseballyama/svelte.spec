<script>
	let a = $state(7);
	let b = $state(5);
	let s = $state('b');
	let f = $state(false);
	let xs = $state([6]);
	let os = $state([{ id: 4, t: 'x y' }, { id: 1, t: 'q' }, { id: 2, t: 'b' }, { id: 5, t: 'q' }]);
	let o = $state({ id: 1, t: 'cd' });
	let tag = $state('b');
	const steps = [
		() => { a = 6; xs = []; os = [{ id: 1, t: 'q' }, { id: 5, t: 'q' }, { id: 4, t: 'x y' }, { id: 2, t: 'q' }]; o = { id: 2, t: 'q' }; tag = 'svg'; },
		() => { a = 1; b = 9; o = { id: 1, t: 'cd' }; tag = 'section'; },
		() => { f = true; os = [{ id: 4, t: 'x y' }, { id: 5, t: 'q' }, { id: 1, t: 'q' }]; },
	];
	let step = 0;
</script>

<output><div>{#each xs.length > 2 ? xs : [] as x}<i>*</i>{:else}<b>empty</b>{/each}</div></output>
<button onclick={() => steps[step++]()}>next</button>
