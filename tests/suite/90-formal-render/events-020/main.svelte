<script>
	let a = $state(3);
	let b = $state(3);
	let s = $state('q');
	let f = $state(false);
	let xs = $state([1]);
	let os = $state([{ id: 2, t: 'a' }, { id: 6, t: 'cd' }, { id: 5, t: 'b' }, { id: 4, t: 'a' }]);
	let o = $state({ id: 9, t: 'cd' });
	let tag = $state('div');
	// the handler H(label, stop) of the model (formal/lean/SvelteRender/Tiny.lean)
	const H = (label, stop) => (e) => {
		console.log(label);
		if (stop) e.stopPropagation();
	};
	const steps = [
		() => { b = 0; xs = [1, 7]; os = [{ id: 5, t: 'cd' }, { id: 6, t: 'a' }, { id: 3, t: 'q' }, { id: 1, t: 'cd' }]; o = { id: 3, t: 'a' }; },
		() => { b = 8; s = 'x y'; f = true; xs = [7, 8, 1]; os = [{ id: 5, t: 'x y' }]; o = { id: 3, t: 'x y' }; tag = null; },
		() => { a = 6; tag = 'div'; },
		() => { a = 3; b = 2; f = false; xs = [8, 7]; os = [{ id: 6, t: 'cd' }, { id: 1, t: 'q' }, { id: 5, t: 'q' }, { id: 2, t: 'a' }, { id: 4, t: 'b' }]; o = { id: 9, t: 'b' }; tag = 'svg'; },
	];
	let step = 0;
</script>

<svelte:window onclick={H('w', false)} /><svelte:body onclick={H('body', false)} />
<output><div onclick={H('d', false)}><section onclick={H('c', true)}><span onclick={H('s', false)}>{b}</span><b>b</b>{#each xs as x}<i onclick={H('i' + x, x % 2 === 0)}>{x}</i>{/each}</section><p onclick={H('p', a > 4)}>p</p></div></output>
<button onclick={() => steps[step++]()}>next</button>
