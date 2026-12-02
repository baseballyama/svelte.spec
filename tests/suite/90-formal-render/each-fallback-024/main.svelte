<script>
	let a = $state(3);
	let b = $state(3);
	let s = $state('a');
	let f = $state(true);
	let xs = $state([1, 3]);
	let os = $state([{ id: 1, t: 'q' }]);
	let o = $state({ id: 9, t: 'a' });
	let tag = $state('svg');
	const steps = [
		() => { b = 9; s = 'b'; os = [{ id: 9, t: 'n' }, { id: 1, t: 'q' }]; tag = 'span'; },
		() => { b = 2; s = 'x y'; xs = [5, 6, 1, 2]; os = [{ id: 9, t: 'n' }]; o = { id: 8, t: 'cd' }; tag = null; },
		() => { b = 8; s = 'a'; xs = [5, 7, 8]; os = [{ id: 9, t: 'q' }]; o = { id: 6, t: 'a' }; },
		() => { s = 'b'; xs = []; os = [{ id: 9, t: 'a' }]; o = { id: 7, t: 'q' }; },
	];
	let step = 0;
</script>

<output><div>{#each f ? xs : null as x}<i>*</i>{:else}<b>empty</b>{/each}</div></output>
<button onclick={() => steps[step++]()}>next</button>
