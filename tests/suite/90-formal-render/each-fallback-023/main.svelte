<script>
	let a = $state(6);
	let b = $state(6);
	let s = $state('q');
	let f = $state(false);
	let xs = $state([5, 2, 6, 3, 4]);
	let os = $state([{ id: 6, t: 'q' }, { id: 5, t: 'cd' }]);
	let o = $state({ id: 7, t: 'q' });
	let tag = $state('svg');
	const steps = [
		() => { a = 7; b = 2; s = 'b'; xs = []; os = [{ id: 6, t: 'b' }]; o = { id: 2, t: 'b' }; },
		() => { os = [{ id: 6, t: 'q' }]; o = { id: 2, t: 'a' }; tag = 'section'; },
		() => { a = 4; b = 6; xs = [4, 3, 5, 1]; os = [{ id: 6, t: 'cd' }]; },
	];
	let step = 0;
</script>

<output><div>{#each xs as x}<i>*</i>{:else}<b>empty</b>{/each}</div></output>
<button onclick={() => steps[step++]()}>next</button>
