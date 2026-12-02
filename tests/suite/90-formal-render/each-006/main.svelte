<script>
	let a = $state(1);
	let b = $state(3);
	let s = $state('cd');
	let f = $state(true);
	let xs = $state([1, 3, 6, 5]);
	let os = $state([{ id: 1, t: 'cd' }, { id: 2, t: 'q' }, { id: 5, t: 'b' }, { id: 6, t: 'cd' }, { id: 4, t: 'x y' }]);
	let o = $state(null);
	let tag = $state('div');
	const steps = [
		() => { xs = [3, 5, 1, 6]; os = [{ id: 1, t: 'cd' }, { id: 2, t: 'q' }]; o = { id: 3, t: 'x y' }; tag = 'section'; },
		() => { s = 'b'; f = false; xs = [1, 5, 7, 3, 6]; },
		() => { b = 0; f = true; xs = [5, 1]; tag = 'span'; },
		() => { a = 8; f = false; xs = [5, 7]; os = [{ id: 1, t: 'a' }, { id: 2, t: 'b' }, { id: 6, t: 'cd' }, { id: 3, t: 'cd' }, { id: 5, t: 'cd' }]; o = { id: 2, t: 'x y' }; },
	];
	let step = 0;
</script>

<output><ul>{#each xs as x, i (x)}<li>{x}:{i}</li>{!f}{/each}</ul></output>
<button onclick={() => steps[step++]()}>next</button>
