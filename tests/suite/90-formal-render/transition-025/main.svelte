<script>
	let a = $state(0);
	let b = $state(0);
	let s = $state('x y');
	let f = $state(true);
	let xs = $state([5, 2, 6, 4, 3]);
	let os = $state([{ id: 5, t: 'a' }, { id: 6, t: 'a' }]);
	let o = $state({ id: 3, t: 'b' });
	let tag = $state('span');
	const fade_ = () => ({ duration: 100, css: (t) => 'opacity: ' + t });
	const steps = [
		() => { a = 5; b = 4; xs = [4, 2, 7, 3, 5, 6]; os = [{ id: 9, t: 'n' }, { id: 5, t: 'b' }]; o = { id: 4, t: 'a' }; tag = 'svg'; },
		() => { b = 5; s = 'q'; f = false; xs = [2, 7, 4]; os = [{ id: 6, t: 'q' }, { id: 2, t: 'a' }, { id: 3, t: 'q' }]; o = { id: 2, t: 'b' }; tag = 'div'; },
		() => { s = 'b'; xs = [5, 3, 6, 4]; os = [{ id: 6, t: 'q' }, { id: 2, t: 'x y' }]; o = { id: 6, t: 'x y' }; },
	];
	let step = 0;
</script>

<output><ul>{#each xs as x (x)}<li transition:fade_|global>{x}</li>{/each}</ul></output>
<button onclick={() => steps[step++]()}>next</button>
