<script>
	let a = $state(1);
	let b = $state(5);
	let s = $state('q');
	let f = $state(true);
	let xs = $state([1]);
	let os = $state([{ id: 6, t: 'q' }, { id: 3, t: 'b' }, { id: 2, t: 'q' }, { id: 1, t: 'cd' }]);
	let o = $state({ id: 3, t: 'cd' });
	let tag = $state('div');
	// the handler H(label, stop) of the model (formal/lean/SvelteRender/Tiny.lean)
	const H = (label, stop) => (e) => {
		console.log(label);
		if (stop) e.stopPropagation();
	};
	const steps = [
		() => { a = 9; b = 3; s = 'b'; os = [{ id: 6, t: 'q' }, { id: 3, t: 'b' }, { id: 9, t: 'n' }]; o = null; },
		() => { b = 7; os = [{ id: 6, t: 'x y' }, { id: 9, t: 'n' }, { id: 3, t: 'b' }]; o = { id: 8, t: 'x y' }; tag = 'span'; },
		() => { a = 4; f = false; xs = [1, 7, 8]; os = [{ id: 9, t: 'n' }, { id: 6, t: 'x y' }]; tag = 'svg'; },
		() => { a = 2; b = 3; f = true; xs = [8, 1, 7]; os = [{ id: 9, t: 'n' }]; },
	];
	let step = 0;
</script>

<svelte:window onclick={H('w', false)} /><svelte:body onclick={H('body', true)} />
<output><div onclick={H('d', false)}><section onclick={H('c', false)}><span onclick={H('s', true)}>{a * 2}</span><b>b</b>{#if f}<em onclick={H('e', false)}>e</em>{:else}<u>u</u>{/if}</section><p onclick={f ? null : H('p', a > 4)}>p</p></div></output>
<button onclick={() => steps[step++]()}>next</button>
