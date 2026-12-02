<script>
	let a = $state(1);
	let b = $state(0);
	let s = $state('b');
	let f = $state(false);
	let xs = $state([1, 5, 4, 3, 2]);
	let os = $state([{ id: 4, t: 'q' }, { id: 3, t: 'b' }, { id: 1, t: 'x y' }, { id: 2, t: 'x y' }]);
	let o = $state(null);
	let tag = $state('div');
	const steps = [
		() => { a = 0; b = 9; s = 'x y'; xs = [4, 1, 7, 8, 3, 5]; os = [{ id: 3, t: 'cd' }, { id: 4, t: 'q' }, { id: 1, t: 'q' }]; tag = 'span'; },
		() => { b = 5; s = 'b'; xs = []; os = [{ id: 3, t: 'cd' }, { id: 4, t: 'cd' }]; o = { id: 5, t: 'a' }; tag = null; },
	];
	let step = 0;
</script>

<output><ul>{#each xs as x, i}<li>{x}:{i}</li>{/each}</ul></output>
<button onclick={() => steps[step++]()}>next</button>
