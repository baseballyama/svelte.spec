<script>
	let a = $state(6);
	let b = $state(0);
	let s = $state('cd');
	let f = $state(false);
	let xs = $state([2, 6, 5, 3, 1]);
	let os = $state([{ id: 5, t: 'a' }]);
	let o = $state({ id: 7, t: 'x y' });
	let tag = $state('section');
	// the handler H(label, stop) of the model (formal/lean/SvelteRender/Tiny.lean)
	const H = (label, stop) => (e) => {
		console.log(label);
		if (stop) e.stopPropagation();
	};
	const steps = [
		() => { a = 9; xs = []; os = [{ id: 5, t: 'b' }]; o = null; },
		() => { b = 1; xs = [5, 2, 6, 1]; os = [{ id: 9, t: 'n' }, { id: 5, t: 'q' }]; },
	];
	let step = 0;
</script>

<svelte:window onclick={H('w', false)} /><svelte:document onclick={H('doc', false)} /><svelte:body onclick={H('body', f)} />
<output><div onclick={H('d', true)}><section onclick={H('c', f)}><span onclick={H('s', a > 4)}>{b}</span><b>b</b>{#each xs as x (x)}<i onclick={H('i' + x, x % 2 === 0)}>{x}</i>{/each}</section><p onclick={H('p', false)}>p</p></div></output>
<button onclick={() => steps[step++]()}>next</button>
