<script>
	let a = $state(8);
	let b = $state(2);
	let s = $state('q');
	let f = $state(false);
	let xs = $state([]);
	let os = $state([]);
	let o = $state({ id: 9, t: 'q' });
	let tag = $state('span');
	const steps = [
		() => { a = 7; os = [{ id: 5, t: 'a' }]; o = { id: 2, t: 'x y' }; },
		() => { a = 5; b = 9; s = 'cd'; os = []; },
	];
	let step = 0;
</script>

<output><div>{#each f ? xs : null as x}<i>*</i>{:else}<b>empty</b>{/each}</div></output>
<button onclick={() => steps[step++]()}>next</button>
