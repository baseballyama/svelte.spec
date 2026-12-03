<script>
	let a = $state(8);
	let b = $state(6);
	let s = $state('cd');
	let f = $state(true);
	let xs = $state([1, 5, 4, 2]);
	let os = $state([{ id: 6, t: 'x y' }, { id: 1, t: 'b' }]);
	let o = $state({ id: 6, t: 'cd' });
	let tag = $state('span');
	const fade_ = () => ({ duration: 100, css: (t) => 'opacity: ' + t });
	const steps = [
		() => { a = 1; b = 8; xs = [4, 7, 5, 1]; os = [{ id: 6, t: 'x y' }]; o = { id: 9, t: 'x y' }; },
		() => { a = 7; xs = [1, 3, 6, 4]; os = [{ id: 9, t: 'n' }, { id: 6, t: 'a' }]; o = null; tag = null; },
		() => { f = false; xs = [7, 3, 1]; os = [{ id: 6, t: 'a' }, { id: 9, t: 'n' }]; },
		() => { f = true; tag = 'section'; },
	];
	let step = 0;
</script>

<output><ul>{#each xs as x (x)}<li transition:fade_|global>{x}</li>{/each}</ul></output>
<button onclick={() => steps[step++]()}>next</button>
