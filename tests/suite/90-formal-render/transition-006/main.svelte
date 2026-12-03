<script>
	let a = $state(4);
	let b = $state(3);
	let s = $state('x y');
	let f = $state(false);
	let xs = $state([2]);
	let os = $state([]);
	let o = $state({ id: 5, t: 'x y' });
	let tag = $state('svg');
	const fade_ = () => ({ duration: 100, css: (t) => 'opacity: ' + t });
	const steps = [
		() => { a = 9; b = 4; s = 'q'; os = [{ id: 3, t: 'x y' }, { id: 1, t: 'cd' }, { id: 5, t: 'cd' }, { id: 2, t: 'b' }]; o = null; tag = 'section'; },
		() => { s = 'cd'; xs = [7, 2]; os = [{ id: 2, t: 'x y' }, { id: 1, t: 'cd' }, { id: 3, t: 'b' }, { id: 4, t: 'b' }, { id: 6, t: 'x y' }]; tag = 'span'; },
		() => { s = 'q'; f = true; xs = [8, 7, 2]; os = [{ id: 2, t: 'x y' }, { id: 3, t: 'cd' }, { id: 1, t: 'b' }]; },
		() => { b = 9; xs = [7, 8]; os = [{ id: 9, t: 'n' }, { id: 2, t: 'x y' }, { id: 3, t: 'cd' }]; tag = null; },
	];
	let step = 0;
</script>

<output><ul>{#each xs as x (x)}<li transition:fade_>{x}</li>{/each}</ul></output>
<button onclick={() => steps[step++]()}>next</button>
