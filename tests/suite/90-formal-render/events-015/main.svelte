<script>
	let a = $state(2);
	let b = $state(1);
	let s = $state('x y');
	let f = $state(true);
	let xs = $state([6]);
	let os = $state([{ id: 1, t: 'x y' }, { id: 3, t: 'q' }, { id: 2, t: 'q' }, { id: 5, t: 'b' }, { id: 4, t: 'a' }]);
	let o = $state({ id: 6, t: 'x y' });
	let tag = $state('section');
	// the handler H(label, stop) of the model (formal/lean/SvelteRender/Tiny.lean)
	const H = (label, stop) => (e) => {
		console.log(label);
		if (stop) e.stopPropagation();
	};
	const steps = [
		() => { b = 3; xs = [7, 6]; os = [{ id: 3, t: 'q' }, { id: 4, t: 'a' }, { id: 2, t: 'q' }, { id: 1, t: 'x y' }, { id: 5, t: 'b' }]; tag = 'svg'; },
		() => { b = 0; s = 'a'; xs = [1]; os = [{ id: 3, t: 'b' }, { id: 2, t: 'a' }, { id: 4, t: 'b' }]; o = { id: 2, t: 'x y' }; tag = 'span'; },
		() => { a = 5; xs = [1, 7]; os = [{ id: 3, t: 'b' }, { id: 9, t: 'n' }, { id: 2, t: 'b' }]; o = { id: 5, t: 'a' }; },
	];
	let step = 0;
</script>

<svelte:window onclick={H('w', false)} />
<output><div onclick={H('d', a > 4)}><section onclick={H('c', false)}><span onclick={H('s', true)}>{s + '!'}</span><b>b</b>{#each xs as x (x)}<i onclick={H('i' + x, x % 2 === 0)}>{x}</i>{/each}</section><p onclick={f ? null : H('p', f)}>p</p></div></output>
<button onclick={() => steps[step++]()}>next</button>
