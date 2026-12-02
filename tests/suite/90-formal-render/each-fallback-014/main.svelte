<script>
	let a = $state(9);
	let b = $state(3);
	let s = $state('cd');
	let f = $state(false);
	let xs = $state([]);
	let os = $state([{ id: 4, t: 'x y' }, { id: 1, t: 'a' }, { id: 5, t: 'a' }, { id: 3, t: 'q' }, { id: 2, t: 'q' }]);
	let o = $state({ id: 4, t: 'q' });
	let tag = $state(null);
	const steps = [
		() => { xs = [1]; os = [{ id: 4, t: 'x y' }, { id: 1, t: 'cd' }]; },
		() => { a = 8; b = 4; s = 'q'; f = true; os = [{ id: 1, t: 'a' }, { id: 4, t: 'x y' }]; o = { id: 7, t: 'b' }; },
	];
	let step = 0;
</script>

<output><div>{#each xs as x}<i>*</i>{:else}<b>empty</b>{/each}</div></output>
<button onclick={() => steps[step++]()}>next</button>
