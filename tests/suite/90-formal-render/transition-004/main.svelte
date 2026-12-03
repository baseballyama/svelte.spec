<script>
	let a = $state(0);
	let b = $state(8);
	let s = $state('cd');
	let f = $state(true);
	let xs = $state([5, 2, 1, 3]);
	let os = $state([]);
	let o = $state(null);
	let tag = $state('div');
	const fade_ = () => ({ duration: 100, css: (t) => 'opacity: ' + t });
	const steps = [
		() => { a = 9; s = 'b'; xs = [5, 7, 8, 1, 2, 3]; os = [{ id: 2, t: 'a' }]; },
		() => { a = 5; b = 7; xs = [8, 5, 7]; os = [{ id: 4, t: 'a' }, { id: 6, t: 'q' }]; o = { id: 7, t: 'cd' }; },
		() => { xs = [8]; os = [{ id: 6, t: 'q' }, { id: 4, t: 'a' }]; },
		() => { a = 7; b = 2; s = 'cd'; xs = [7, 8]; os = [{ id: 6, t: 'q' }, { id: 4, t: 'a' }, { id: 9, t: 'n' }]; },
	];
	let step = 0;
</script>

<output><ul>{#each xs as x (x)}<li transition:fade_|global>{x}</li>{/each}</ul></output>
<button onclick={() => steps[step++]()}>next</button>
