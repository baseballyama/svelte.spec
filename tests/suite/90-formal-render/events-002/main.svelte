<script>
	let a = $state(9);
	let b = $state(2);
	let s = $state('x y');
	let f = $state(false);
	let xs = $state([4, 1, 6, 3]);
	let os = $state([{ id: 2, t: 'cd' }]);
	let o = $state(null);
	let tag = $state('div');
	// the handler H(label, stop) of the model (formal/lean/SvelteRender/Tiny.lean)
	const H = (label, stop) => (e) => {
		console.log(label);
		if (stop) e.stopPropagation();
	};
	const steps = [
		() => { xs = [4]; os = [{ id: 2, t: 'b' }]; tag = 'section'; },
		() => { b = 1; s = 'cd'; xs = [8, 7, 4]; o = { id: 4, t: 'x y' }; tag = null; },
		() => { os = []; o = { id: 7, t: 'cd' }; tag = 'span'; },
		() => { b = 0; f = true; os = [{ id: 5, t: 'b' }]; o = { id: 7, t: 'b' }; tag = 'div'; },
	];
	let step = 0;
</script>

<svelte:window onclick={H('w', false)} /><svelte:document onclick={H('doc', true)} /><svelte:body onclick={H('body', a > 4)} />
<output><div onclick={H('d', true)}><section onclick={H('c', false)}><span onclick={H('s', false)}>{f}</span><b>b</b>{#if a + 3 % 2 === 0}<em onclick={H('e', false)}>e</em>{:else}<u>u</u>{/if}</section><p onclick={H('p', false)}>p</p></div></output>
<button onclick={() => steps[step++]()}>next</button>
