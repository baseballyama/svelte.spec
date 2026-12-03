<script>
	let a = $state(3);
	let b = $state(1);
	let s = $state('cd');
	let f = $state(false);
	let xs = $state([4, 2, 5, 3, 6]);
	let os = $state([{ id: 2, t: 'cd' }, { id: 4, t: 'x y' }]);
	let o = $state({ id: 7, t: 'a' });
	let tag = $state('svg');
	const fade_ = () => ({ duration: 100, css: (t) => 'opacity: ' + t });
	const steps = [
		() => { b = 0; s = 'a'; os = [{ id: 2, t: 'b' }]; o = { id: 7, t: 'b' }; },
		() => { a = 5; b = 9; s = 'x y'; f = true; xs = [5, 6, 3]; },
		() => { a = 7; xs = [7, 5, 6]; os = [{ id: 9, t: 'n' }, { id: 2, t: 'b' }]; o = { id: 2, t: 'a' }; },
		() => { a = 2; f = false; xs = [6, 7, 5]; os = [{ id: 9, t: 'cd' }]; o = { id: 1, t: 'x y' }; tag = 'div'; },
	];
	let step = 0;
</script>

<output><ul>{#each xs as x (x)}<li transition:fade_>{x}</li>{/each}</ul></output>
<button onclick={() => steps[step++]()}>next</button>
