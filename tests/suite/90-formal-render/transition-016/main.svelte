<script>
	let a = $state(5);
	let b = $state(9);
	let s = $state('cd');
	let f = $state(true);
	let xs = $state([3, 5, 4, 6, 2]);
	let os = $state([{ id: 1, t: 'b' }, { id: 5, t: 'q' }, { id: 2, t: 'b' }, { id: 4, t: 'a' }]);
	let o = $state({ id: 4, t: 'cd' });
	let tag = $state('section');
	const fade_ = () => ({ duration: 100, css: (t) => 'opacity: ' + t });
	const steps = [
		() => { s = 'a'; xs = [7, 5, 4, 3, 6]; os = [{ id: 1, t: 'cd' }]; o = { id: 3, t: 'q' }; },
		() => { a = 2; b = 1; xs = [7, 4, 5, 3]; tag = null; },
		() => { a = 0; b = 0; f = false; xs = [8, 4, 3, 7, 5]; o = null; tag = 'span'; },
		() => { a = 1; f = true; xs = [3, 6, 1, 4, 2]; os = [{ id: 1, t: 'cd' }, { id: 9, t: 'n' }]; o = { id: 9, t: 'x y' }; tag = null; },
	];
	let step = 0;
</script>

<output><ul>{#each xs as x (x)}<li transition:fade_>{x}</li>{/each}</ul></output>
<button onclick={() => steps[step++]()}>next</button>
