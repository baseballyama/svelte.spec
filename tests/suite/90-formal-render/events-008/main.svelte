<script>
	let a = $state(4);
	let b = $state(1);
	let s = $state('x y');
	let f = $state(true);
	let xs = $state([2, 4]);
	let os = $state([{ id: 5, t: 'q' }, { id: 2, t: 'q' }, { id: 4, t: 'q' }]);
	let o = $state({ id: 3, t: 'a' });
	let tag = $state('b');
	// the handler H(label, stop) of the model (formal/lean/SvelteRender/Tiny.lean)
	const H = (label, stop) => (e) => {
		console.log(label);
		if (stop) e.stopPropagation();
	};
	const steps = [
		() => { b = 2; f = false; os = [{ id: 4, t: 'x y' }, { id: 5, t: 'q' }, { id: 2, t: 'x y' }]; o = { id: 6, t: 'x y' }; },
		() => { b = 6; s = 'b'; xs = [1, 3, 5, 2]; os = [{ id: 2, t: 'q' }, { id: 9, t: 'n' }, { id: 4, t: 'x y' }, { id: 5, t: 'b' }]; o = { id: 8, t: 'q' }; tag = 'span'; },
		() => { a = 3; s = 'a'; xs = [3, 1, 5, 2]; os = [{ id: 6, t: 'b' }, { id: 5, t: 'b' }, { id: 2, t: 'q' }, { id: 3, t: 'x y' }]; o = null; },
		() => { b = 4; f = true; os = [{ id: 5, t: 'b' }, { id: 3, t: 'a' }, { id: 6, t: 'a' }, { id: 2, t: 'q' }]; tag = 'section'; },
	];
	let step = 0;
</script>

<svelte:window onclick={H('w', false)} /><svelte:body onclick={H('body', true)} />
<output><div onclick={H('d', true)}><section onclick={H('c', false)}><span onclick={H('s', a > 4)}>{b + 3 > 2}</span><b>b</b>{#if b * 2 > 2}<em onclick={H('e', false)}>e</em>{:else}<u>u</u>{/if}</section><p onclick={H('p', false)}>p</p></div></output>
<button onclick={() => steps[step++]()}>next</button>
