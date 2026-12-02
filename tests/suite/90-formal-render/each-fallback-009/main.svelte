<script>
	let a = $state(7);
	let b = $state(9);
	let s = $state('cd');
	let f = $state(true);
	let xs = $state([]);
	let os = $state([{ id: 6, t: 'x y' }, { id: 3, t: 'x y' }]);
	let o = $state({ id: 3, t: 'b' });
	let tag = $state('span');
	const steps = [
		() => { a = 6; xs = [7, 2]; o = { id: 3, t: 'cd' }; },
		() => { a = 0; b = 7; f = false; os = [{ id: 9, t: 'n' }, { id: 6, t: 'x y' }]; o = null; },
		() => { a = 7; xs = [6, 2, 1, 4, 5]; o = { id: 1, t: 'x y' }; },
	];
	let step = 0;
</script>

<output><div>{#each f ? xs : null as x}<i>*</i>{:else}<b>empty</b>{/each}</div></output>
<button onclick={() => steps[step++]()}>next</button>
