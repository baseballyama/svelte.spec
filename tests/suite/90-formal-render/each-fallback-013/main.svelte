<script>
	let a = $state(4);
	let b = $state(5);
	let s = $state('a');
	let f = $state(false);
	let xs = $state([2, 3, 4, 1]);
	let os = $state([]);
	let o = $state(null);
	let tag = $state('svg');
	const steps = [
		() => { a = 0; xs = [2, 7, 3, 4]; tag = 'b'; },
		() => { a = 9; b = 2; xs = [4, 3, 5]; },
		() => { b = 8; f = true; xs = []; os = [{ id: 4, t: 'q' }, { id: 5, t: 'a' }]; tag = 'span'; },
	];
	let step = 0;
</script>

<output><div>{#each xs.length > 2 ? xs : [] as x}<i>*</i>{:else}<b>empty</b>{/each}</div></output>
<button onclick={() => steps[step++]()}>next</button>
