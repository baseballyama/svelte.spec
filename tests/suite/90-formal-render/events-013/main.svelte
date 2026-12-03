<script>
	let a = $state(0);
	let b = $state(1);
	let s = $state('cd');
	let f = $state(true);
	let xs = $state([1, 3, 4]);
	let os = $state([{ id: 5, t: 'b' }, { id: 1, t: 'x y' }, { id: 6, t: 'cd' }]);
	let o = $state({ id: 7, t: 'b' });
	let tag = $state('span');
	// the handler H(label, stop) of the model (formal/lean/SvelteRender/Tiny.lean)
	const H = (label, stop) => (e) => {
		console.log(label);
		if (stop) e.stopPropagation();
	};
	const steps = [
		() => { s = 'a'; xs = [1]; os = [{ id: 5, t: 'b' }, { id: 1, t: 'x y' }]; },
		() => { s = 'b'; f = false; xs = [7, 1]; os = [{ id: 1, t: 'x y' }, { id: 5, t: 'b' }, { id: 9, t: 'n' }]; },
		() => { a = 1; f = true; xs = [1, 7, 8]; os = [{ id: 9, t: 'n' }, { id: 1, t: 'a' }]; },
		() => { a = 8; b = 5; xs = [7, 1]; os = [{ id: 1, t: 'a' }, { id: 9, t: 'n' }]; o = { id: 1, t: 'cd' }; tag = 'svg'; },
	];
	let step = 0;
</script>

<svelte:window onclick={H('w', false)} />
<output><div onclick={H('d', false)}><section onclick={H('c', a > 4)}><span onclick={H('s', false)}>{a % 3 % 2 === 0}</span><b>b</b>{#each xs as x (x)}<i onclick={H('i' + x, x % 2 === 0)}>{x}</i>{/each}</section><p onclick={H('p', f)}>p</p></div></output>
<button onclick={() => steps[step++]()}>next</button>
