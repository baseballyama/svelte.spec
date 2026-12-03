<script>
	let a = $state(2);
	let b = $state(0);
	let s = $state('cd');
	let f = $state(true);
	let xs = $state([1, 6, 5, 4, 3]);
	let os = $state([{ id: 2, t: 'x y' }, { id: 4, t: 'a' }, { id: 1, t: 'cd' }, { id: 3, t: 'a' }, { id: 5, t: 'q' }]);
	let o = $state({ id: 4, t: 'x y' });
	let tag = $state(null);
	// the handler H(label, stop) of the model (formal/lean/SvelteRender/Tiny.lean)
	const H = (label, stop) => (e) => {
		console.log(label);
		if (stop) e.stopPropagation();
	};
	const steps = [
		() => { a = 5; os = [{ id: 2, t: 'x y' }, { id: 4, t: 'a' }]; o = { id: 7, t: 'cd' }; },
		() => { a = 4; b = 2; xs = [1, 7]; os = [{ id: 2, t: 'b' }, { id: 9, t: 'n' }]; tag = 'span'; },
		() => { a = 3; s = 'b'; f = false; },
	];
	let step = 0;
</script>

<svelte:window onclick={H('w', false)} /><svelte:document onclick={H('doc', a > 4)} /><svelte:body onclick={H('body', f)} />
<output><div onclick={H('d', false)}><section><span onclick={H('s', false)}>{b % 3}</span><b>b</b>{#each xs as x (x)}<i onclick={H('i' + x, x % 2 === 0)}>{x}</i>{/each}</section><p onclick={f ? null : H('p', false)}>p</p></div></output>
<button onclick={() => steps[step++]()}>next</button>
