<script>
	let a = $state(0);
	let b = $state(8);
	let s = $state('b');
	let f = $state(false);
	let xs = $state([1, 2]);
	let os = $state([{ id: 2, t: 'x y' }, { id: 3, t: 'a' }, { id: 6, t: 'a' }, { id: 4, t: 'a' }]);
	let o = $state({ id: 8, t: 'b' });
	let tag = $state('section');
	// the handler H(label, stop) of the model (formal/lean/SvelteRender/Tiny.lean)
	const H = (label, stop) => (e) => {
		console.log(label);
		if (stop) e.stopPropagation();
	};
	const steps = [
		() => { s = 'cd'; xs = [1, 8, 7]; os = [{ id: 2, t: 'x y' }, { id: 3, t: 'q' }, { id: 9, t: 'n' }]; tag = 'svg'; },
		() => { a = 9; b = 5; f = true; xs = [7, 1]; os = [{ id: 3, t: 'b' }]; o = { id: 9, t: 'q' }; },
	];
	let step = 0;
</script>

<svelte:window onclick={H('w', false)} /><svelte:document onclick={H('doc', a > 4)} /><svelte:body onclick={H('body', false)} />
<output><div onclick={H('d', a > 4)}><section><span>{a + 3 > 4 ? 'big' : 'small'}</span><b>b</b>{#if a + 3 > 5}<em onclick={H('e', a > 4)}>e</em>{:else}<u>u</u>{/if}</section><p onclick={H('p', f)}>p</p></div></output>
<button onclick={() => steps[step++]()}>next</button>
