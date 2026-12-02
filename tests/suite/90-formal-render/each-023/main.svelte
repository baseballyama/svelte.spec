<script>
	let a = $state(7);
	let b = $state(8);
	let s = $state('b');
	let f = $state(false);
	let xs = $state([3, 2, 4, 6]);
	let os = $state([{ id: 3, t: 'b' }, { id: 1, t: 'b' }]);
	let o = $state(null);
	let tag = $state('svg');
	const steps = [
		() => { a = 6; b = 0; s = 'x y'; xs = [2, 7, 3]; os = [{ id: 3, t: 'b' }]; o = { id: 5, t: 'cd' }; tag = 'div'; },
		() => { b = 2; xs = [3, 7, 8, 2]; },
	];
	let step = 0;
</script>

<output><ul>{#each xs as x, i (x)}<li>{x}:{i}</li>{:else}<li>none</li>{/each}</ul></output>
<button onclick={() => steps[step++]()}>next</button>
