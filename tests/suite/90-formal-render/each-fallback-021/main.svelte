<script>
	let a = $state(8);
	let b = $state(3);
	let s = $state('cd');
	let f = $state(true);
	let xs = $state([1, 2, 5, 4]);
	let os = $state([{ id: 2, t: 'cd' }, { id: 3, t: 'b' }, { id: 4, t: 'a' }]);
	let o = $state({ id: 2, t: 'b' });
	let tag = $state(null);
	const steps = [
		() => { xs = [2, 1, 4, 5]; os = [{ id: 2, t: 'b' }, { id: 4, t: 'a' }, { id: 9, t: 'n' }, { id: 3, t: 'b' }]; },
		() => { a = 1; b = 7; s = 'q'; f = false; xs = [7, 1, 8, 2]; os = [{ id: 2, t: 'b' }]; },
		() => { a = 0; b = 0; xs = []; os = [{ id: 2, t: 'b' }, { id: 9, t: 'n' }]; o = null; },
	];
	let step = 0;
</script>

<output><div>{#each f ? xs : null as x}<i>*</i>{:else}<b>empty</b>{/each}</div></output>
<button onclick={() => steps[step++]()}>next</button>
