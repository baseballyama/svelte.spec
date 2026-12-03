<script>
	let a = $state(8);
	let b = $state(3);
	let s = $state('q');
	let f = $state(false);
	let xs = $state([6, 4, 3, 1]);
	let os = $state([{ id: 1, t: 'cd' }, { id: 3, t: 'cd' }, { id: 6, t: 'x y' }, { id: 2, t: 'q' }]);
	let o = $state(null);
	let tag = $state(null);
	// the handler H(label, stop) of the model (formal/lean/SvelteRender/Tiny.lean)
	const H = (label, stop) => (e) => {
		console.log(label);
		if (stop) e.stopPropagation();
	};
	const steps = [
		() => { a = 7; b = 9; s = 'b'; os = [{ id: 1, t: 'cd' }]; o = { id: 8, t: 'x y' }; },
		() => { f = true; xs = [2, 1, 4, 3, 5]; os = [{ id: 9, t: 'n' }, { id: 1, t: 'q' }]; o = { id: 9, t: 'q' }; },
		() => { b = 0; xs = [6, 2]; os = [{ id: 9, t: 'b' }]; tag = 'div'; },
		() => { a = 8; b = 7; os = [{ id: 9, t: 'q' }]; },
	];
	let step = 0;
</script>

<svelte:window onclick={H('w', false)} />
<output><div onclick={H('d', f)}><section><span onclick={H('s', false)}>{f}</span><b>b</b>{#each xs as x}<i onclick={H('i' + x, x % 2 === 0)}>{x}</i>{/each}</section><p onclick={H('p', false)}>p</p></div></output>
<button onclick={() => steps[step++]()}>next</button>
