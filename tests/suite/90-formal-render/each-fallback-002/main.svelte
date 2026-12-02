<script>
	let a = $state(6);
	let b = $state(0);
	let s = $state('cd');
	let f = $state(false);
	let xs = $state([]);
	let os = $state([]);
	let o = $state({ id: 4, t: 'x y' });
	let tag = $state('b');
	const steps = [
		() => { a = 1; s = 'a'; f = true; xs = [4, 5]; },
		() => { b = 9; s = 'q'; f = false; xs = [7, 4]; os = [{ id: 3, t: 'x y' }, { id: 5, t: 'q' }, { id: 6, t: 'b' }, { id: 4, t: 'q' }, { id: 1, t: 'x y' }]; o = { id: 2, t: 'x y' }; },
	];
	let step = 0;
</script>

<output><div>{#each f ? xs : null as x}<i>*</i>{:else}<b>empty</b>{/each}</div></output>
<button onclick={() => steps[step++]()}>next</button>
