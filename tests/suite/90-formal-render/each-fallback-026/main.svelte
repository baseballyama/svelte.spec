<script>
	let a = $state(5);
	let b = $state(9);
	let s = $state('a');
	let f = $state(true);
	let xs = $state([2, 4, 5]);
	let os = $state([]);
	let o = $state({ id: 6, t: 'b' });
	let tag = $state('b');
	const steps = [
		() => { s = 'q'; xs = []; os = [{ id: 5, t: 'a' }]; tag = 'svg'; },
		() => { b = 0; os = [{ id: 5, t: 'a' }, { id: 9, t: 'n' }]; o = { id: 1, t: 'a' }; },
	];
	let step = 0;
</script>

<output><div>{#each xs as x}<i>*</i>{:else}<b>empty</b>{/each}</div></output>
<button onclick={() => steps[step++]()}>next</button>
