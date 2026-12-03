<script>
	let a = $state(9);
	let b = $state(5);
	let s = $state('q');
	let f = $state(true);
	let xs = $state([1, 2, 4, 3, 5]);
	let os = $state([{ id: 4, t: 'b' }]);
	let o = $state({ id: 8, t: 'x y' });
	let tag = $state('div');
	// the handler H(label, stop) of the model (formal/lean/SvelteRender/Tiny.lean)
	const H = (label, stop) => (e) => {
		console.log(label);
		if (stop) e.stopPropagation();
	};
	const steps = [
		() => { b = 8; s = 'b'; xs = [2, 3, 4, 5, 6]; o = { id: 5, t: 'a' }; },
		() => { a = 7; o = null; tag = 'b'; },
		() => { a = 0; b = 4; s = 'cd'; f = false; xs = [2]; tag = 'div'; },
		() => { b = 8; xs = [2, 7, 8]; os = [{ id: 4, t: 'b' }, { id: 9, t: 'n' }]; o = { id: 4, t: 'cd' }; tag = 'section'; },
	];
	let step = 0;
</script>

<svelte:window onclick={H('w', false)} /><svelte:document onclick={H('doc', f)} />
<output><div onclick={H('d', a > 4)}><section><span>{b % 3}</span><b>b</b>{#each xs as x}<i onclick={H('i' + x, x % 2 === 0)}>{x}</i>{/each}</section><p onclick={f ? null : H('p', false)}>p</p></div></output>
<button onclick={() => steps[step++]()}>next</button>
