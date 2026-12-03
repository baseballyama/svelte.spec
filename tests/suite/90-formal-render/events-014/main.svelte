<script>
	let a = $state(9);
	let b = $state(5);
	let s = $state('q');
	let f = $state(false);
	let xs = $state([5, 6, 1]);
	let os = $state([{ id: 5, t: 'cd' }, { id: 4, t: 'q' }, { id: 6, t: 'a' }, { id: 3, t: 'a' }, { id: 2, t: 'x y' }]);
	let o = $state({ id: 5, t: 'a' });
	let tag = $state('div');
	// the handler H(label, stop) of the model (formal/lean/SvelteRender/Tiny.lean)
	const H = (label, stop) => (e) => {
		console.log(label);
		if (stop) e.stopPropagation();
	};
	const steps = [
		() => { a = 4; s = 'x y'; xs = [7, 6, 5]; o = { id: 5, t: 'cd' }; },
		() => { b = 7; f = true; xs = [7, 6]; os = [{ id: 9, t: 'n' }, { id: 5, t: 'x y' }]; o = null; },
	];
	let step = 0;
</script>

<svelte:window onclick={H('w', false)} /><svelte:document onclick={H('doc', false)} />
<output><div onclick={H('d', false)}><section><span onclick={H('s', f)}>{a + 1 > 4 ? 'big' : 'small'}</span><b>b</b>{#if xs.length % 2 === 0}<em onclick={H('e', true)}>e</em>{:else}<u>u</u>{/if}</section><p onclick={f ? null : H('p', false)}>p</p></div></output>
<button onclick={() => steps[step++]()}>next</button>
