<script>
	let a = $state(2);
	let b = $state(7);
	let s = $state('a');
	let f = $state(false);
	let xs = $state([2, 1]);
	let os = $state([{ id: 3, t: 'a' }, { id: 1, t: 'a' }, { id: 2, t: 'q' }, { id: 6, t: 'cd' }, { id: 4, t: 'q' }]);
	let o = $state({ id: 4, t: 'b' });
	let tag = $state('section');
	const steps = [
		() => { b = 2; xs = [2, 7, 1]; os = [{ id: 1, t: 'b' }, { id: 2, t: 'b' }, { id: 3, t: 'a' }]; o = { id: 4, t: 'a' }; },
		() => { b = 4; s = 'b'; xs = []; os = [{ id: 2, t: 'q' }, { id: 3, t: 'a' }, { id: 1, t: 'q' }, { id: 9, t: 'n' }]; o = { id: 1, t: 'cd' }; tag = 'b'; },
	];
	let step = 0;
</script>

<output><div>{#each xs.length > 2 ? xs : [] as x}<i>*</i>{:else}<b>empty</b>{/each}</div></output>
<button onclick={() => steps[step++]()}>next</button>
