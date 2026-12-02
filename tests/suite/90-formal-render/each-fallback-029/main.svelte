<script>
	let a = $state(5);
	let b = $state(9);
	let s = $state('a');
	let f = $state(true);
	let xs = $state([]);
	let os = $state([{ id: 1, t: 'b' }, { id: 3, t: 'a' }, { id: 4, t: 'x y' }, { id: 2, t: 'b' }, { id: 6, t: 'q' }]);
	let o = $state(null);
	let tag = $state('section');
	const steps = [
		() => { a = 0; xs = [7, 6, 8, 3]; os = [{ id: 9, t: 'n' }, { id: 1, t: 'b' }]; tag = 'svg'; },
		() => { s = 'q'; xs = [5, 1, 3, 6]; o = { id: 2, t: 'a' }; tag = 'section'; },
		() => { s = 'x y'; os = [{ id: 9, t: 'b' }]; o = { id: 9, t: 'x y' }; },
	];
	let step = 0;
</script>

<output><div>{#each f ? xs : null as x}<i>*</i>{:else}<b>empty</b>{/each}</div></output>
<button onclick={() => steps[step++]()}>next</button>
