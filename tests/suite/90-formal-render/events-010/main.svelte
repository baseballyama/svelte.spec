<script>
	let a = $state(1);
	let b = $state(1);
	let s = $state('x y');
	let f = $state(false);
	let xs = $state([4, 5, 6, 1, 2]);
	let os = $state([{ id: 1, t: 'x y' }, { id: 3, t: 'x y' }]);
	let o = $state(null);
	let tag = $state('b');
	// the handler H(label, stop) of the model (formal/lean/SvelteRender/Tiny.lean)
	const H = (label, stop) => (e) => {
		console.log(label);
		if (stop) e.stopPropagation();
	};
	const steps = [
		() => { xs = [6, 2, 1, 4]; tag = 'span'; },
		() => { f = true; xs = [7, 6, 2]; os = [{ id: 1, t: 'x y' }]; tag = 'div'; },
		() => { a = 5; b = 9; xs = [7]; os = [{ id: 9, t: 'n' }, { id: 1, t: 'a' }]; o = { id: 5, t: 'b' }; },
		() => { a = 7; f = false; xs = [8, 7]; o = { id: 5, t: 'x y' }; tag = 'span'; },
	];
	let step = 0;
</script>

<svelte:window onclick={H('w', false)} /><svelte:body onclick={H('body', false)} />
<output><div onclick={H('d', true)}><section><span>{f}</span><b>b</b>{#each xs as x}<i onclick={H('i' + x, x % 2 === 0)}>{x}</i>{/each}</section><p onclick={f ? null : H('p', a > 4)}>p</p></div></output>
<button onclick={() => steps[step++]()}>next</button>
