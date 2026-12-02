<script>
	let a = $state(6);
	let b = $state(5);
	let s = $state('b');
	let f = $state(true);
	let xs = $state([6, 4, 1]);
	let os = $state([{ id: 2, t: 'b' }, { id: 1, t: 'x y' }, { id: 6, t: 'cd' }, { id: 4, t: 'cd' }]);
	let o = $state(null);
	let tag = $state('svg');
	const steps = [
		() => { s = 'cd'; f = false; xs = []; os = [{ id: 2, t: 'q' }, { id: 9, t: 'n' }]; tag = 'b'; },
		() => { b = 0; xs = [3, 2, 4, 5]; o = { id: 2, t: 'x y' }; },
	];
	let step = 0;
</script>

<output><div>{#each xs as x}<i>*</i>{:else}<b>empty</b>{/each}</div></output>
<button onclick={() => steps[step++]()}>next</button>
