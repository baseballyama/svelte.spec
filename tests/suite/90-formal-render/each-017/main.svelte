<script>
	let a = $state(5);
	let b = $state(2);
	let s = $state('cd');
	let f = $state(false);
	let xs = $state([6, 2, 4, 3, 1]);
	let os = $state([{ id: 6, t: 'a' }]);
	let o = $state(null);
	let tag = $state(null);
	const steps = [
		() => { s = 'x y'; xs = [6, 2, 5, 1, 4]; o = { id: 5, t: 'x y' }; },
		() => { a = 2; b = 6; s = 'q'; xs = [7, 6, 5, 2]; os = [{ id: 6, t: 'x y' }, { id: 9, t: 'n' }]; },
		() => { b = 4; s = 'x y'; xs = [4, 5, 1, 3, 6]; os = [{ id: 6, t: 'x y' }]; tag = 'section'; },
	];
	let step = 0;
</script>

<output><ul>{#each xs as x, i (x)}<li>{x}:{i}</li>{:else}<li>none</li>{/each}</ul></output>
<button onclick={() => steps[step++]()}>next</button>
