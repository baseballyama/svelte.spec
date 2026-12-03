<script>
	let a = $state(3);
	let b = $state(6);
	let s = $state('b');
	let f = $state(false);
	let xs = $state([6, 5, 2, 1, 3]);
	let os = $state([]);
	let o = $state({ id: 2, t: 'a' });
	let tag = $state('span');
	const fade_ = () => ({ duration: 100, css: (t) => 'opacity: ' + t });
	const steps = [
		() => { a = 7; xs = [6, 2, 8, 5, 7]; os = [{ id: 3, t: 'q' }, { id: 5, t: 'x y' }]; o = { id: 4, t: 'a' }; },
		() => { a = 1; f = true; xs = [6]; os = [{ id: 3, t: 'q' }, { id: 5, t: 'q' }]; tag = null; },
		() => { xs = [6, 7]; os = [{ id: 5, t: 'q' }, { id: 3, t: 'x y' }]; o = { id: 9, t: 'q' }; },
		() => { os = [{ id: 5, t: 'cd' }, { id: 3, t: 'b' }]; o = { id: 1, t: 'q' }; },
	];
	let step = 0;
</script>

<output><ul>{#each xs as x (x)}<li transition:fade_|global>{x}</li>{/each}</ul></output>
<button onclick={() => steps[step++]()}>next</button>
