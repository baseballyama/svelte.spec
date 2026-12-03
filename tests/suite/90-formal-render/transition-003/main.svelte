<script>
	let a = $state(8);
	let b = $state(4);
	let s = $state('b');
	let f = $state(false);
	let xs = $state([2, 6, 1, 3]);
	let os = $state([{ id: 6, t: 'q' }]);
	let o = $state({ id: 1, t: 'x y' });
	let tag = $state('span');
	const fade_ = () => ({ duration: 100, css: (t) => 'opacity: ' + t });
	const steps = [
		() => { b = 0; s = 'cd'; xs = [7, 2, 6, 8]; os = [{ id: 6, t: 'x y' }]; tag = 'section'; },
		() => { a = 0; b = 2; xs = [7]; os = [{ id: 6, t: 'a' }]; o = { id: 3, t: 'a' }; },
		() => { b = 8; f = true; xs = [7, 8]; o = { id: 6, t: 'cd' }; tag = 'span'; },
	];
	let step = 0;
</script>

<output><ul>{#each xs as x (x)}<li transition:fade_>{x}</li>{/each}</ul></output>
<button onclick={() => steps[step++]()}>next</button>
