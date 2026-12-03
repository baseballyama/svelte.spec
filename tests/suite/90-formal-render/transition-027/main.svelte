<script>
	let a = $state(3);
	let b = $state(9);
	let s = $state('a');
	let f = $state(false);
	let xs = $state([4, 3, 5, 6]);
	let os = $state([{ id: 5, t: 'b' }, { id: 2, t: 'q' }, { id: 6, t: 'cd' }, { id: 1, t: 'a' }]);
	let o = $state({ id: 1, t: 'q' });
	let tag = $state('section');
	const fade_ = () => ({ duration: 100, css: (t) => 'opacity: ' + t });
	const steps = [
		() => { a = 0; s = 'q'; xs = [6, 3, 5, 4]; tag = 'svg'; },
		() => { b = 7; s = 'b'; xs = [4, 8, 6, 5, 3, 7]; os = [{ id: 2, t: 'b' }, { id: 6, t: 'cd' }, { id: 5, t: 'x y' }]; o = null; tag = null; },
		() => { a = 6; xs = [5, 3, 6, 4]; os = [{ id: 6, t: 'x y' }, { id: 5, t: 'x y' }, { id: 2, t: 'b' }]; o = { id: 5, t: 'q' }; tag = 'svg'; },
		() => { f = true; xs = [3, 6, 5]; os = [{ id: 5, t: 'cd' }, { id: 6, t: 'b' }, { id: 2, t: 'b' }]; },
	];
	let step = 0;
</script>

<output><ul>{#each xs as x (x)}<li transition:fade_|global>{x}</li>{/each}</ul></output>
<button onclick={() => steps[step++]()}>next</button>
