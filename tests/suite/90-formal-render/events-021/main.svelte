<script>
	let a = $state(9);
	let b = $state(9);
	let s = $state('cd');
	let f = $state(false);
	let xs = $state([4, 6]);
	let os = $state([{ id: 3, t: 'q' }]);
	let o = $state({ id: 7, t: 'b' });
	let tag = $state(null);
	// the handler H(label, stop) of the model (formal/lean/SvelteRender/Tiny.lean)
	const H = (label, stop) => (e) => {
		console.log(label);
		if (stop) e.stopPropagation();
	};
	const steps = [
		() => { a = 2; f = true; xs = [4, 7]; os = [{ id: 3, t: 'b' }]; tag = 'b'; },
		() => { a = 8; b = 6; s = 'x y'; f = false; os = [{ id: 2, t: 'cd' }, { id: 4, t: 'a' }, { id: 1, t: 'q' }]; },
		() => { a = 3; f = true; os = [{ id: 2, t: 'cd' }, { id: 9, t: 'n' }, { id: 4, t: 'q' }]; tag = 'span'; },
	];
	let step = 0;
</script>

<svelte:window onclick={H('w', false)} /><svelte:document onclick={H('doc', f)} /><svelte:body onclick={H('body', f)} />
<output><div onclick={H('d', true)}><section onclick={H('c', f)}><span>{b * 2}</span><b>b</b>{#each xs as x (x)}<i onclick={H('i' + x, x % 2 === 0)}>{x}</i>{/each}</section><p onclick={H('p', false)}>p</p></div></output>
<button onclick={() => steps[step++]()}>next</button>
