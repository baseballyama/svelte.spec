<script>
	let a = $state(4);
	let b = $state(3);
	let s = $state('q');
	let f = $state(true);
	let xs = $state([1, 6, 4, 5, 3]);
	let os = $state([{ id: 1, t: 'cd' }, { id: 2, t: 'a' }]);
	let o = $state({ id: 4, t: 'a' });
	let tag = $state(null);
	const fade_ = () => ({ duration: 100, css: (t) => 'opacity: ' + t });
	const steps = [
		() => { xs = [1, 6, 5, 4, 7]; os = [{ id: 1, t: 'q' }, { id: 2, t: 'b' }]; },
		() => { b = 0; s = 'a'; os = [{ id: 2, t: 'b' }, { id: 1, t: 'q' }]; o = { id: 2, t: 'cd' }; },
		() => { a = 0; s = 'b'; xs = [6, 1, 7, 8, 4, 5]; os = [{ id: 2, t: 'b' }, { id: 1, t: 'x y' }]; tag = 'b'; },
	];
	let step = 0;
</script>

<output><ul>{#each xs as x (x)}<li transition:fade_|global>{x}</li>{/each}</ul></output>
<button onclick={() => steps[step++]()}>next</button>
