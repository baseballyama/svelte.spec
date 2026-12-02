<script>
	let a = $state(9);
	let b = $state(6);
	let s = $state('x y');
	let f = $state(true);
	let xs = $state([]);
	let os = $state([{ id: 5, t: 'q' }, { id: 1, t: 'cd' }, { id: 3, t: 'cd' }]);
	let o = $state({ id: 8, t: 'cd' });
	let tag = $state('span');
	const steps = [
		() => { a = 5; f = false; tag = 'svg'; },
		() => { a = 6; b = 1; s = 'q'; os = [{ id: 1, t: 'cd' }, { id: 5, t: 'cd' }]; tag = 'section'; },
		() => { a = 2; xs = [5, 2, 6, 1, 4]; os = [{ id: 9, t: 'n' }, { id: 1, t: 'b' }]; tag = null; },
	];
	let step = 0;
</script>

<output><div>{#each xs as x}<i>*</i>{:else}<b>empty</b>{/each}</div></output>
<button onclick={() => steps[step++]()}>next</button>
