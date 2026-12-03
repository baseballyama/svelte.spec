<script>
	let a = $state(7);
	let b = $state(5);
	let s = $state('b');
	let f = $state(false);
	let xs = $state([6, 5]);
	let os = $state([{ id: 6, t: 'cd' }, { id: 4, t: 'q' }, { id: 3, t: 'b' }]);
	let o = $state({ id: 7, t: 'b' });
	let tag = $state('svg');
	// the handler H(label, stop) of the model (formal/lean/SvelteRender/Tiny.lean)
	const H = (label, stop) => (e) => {
		console.log(label);
		if (stop) e.stopPropagation();
	};
	const steps = [
		() => { a = 6; b = 6; s = 'x y'; xs = [5, 7, 6]; os = [{ id: 4, t: 'a' }, { id: 6, t: 'cd' }]; o = null; },
		() => { s = 'a'; f = true; os = [{ id: 2, t: 'q' }, { id: 5, t: 'cd' }, { id: 3, t: 'x y' }, { id: 4, t: 'q' }]; },
	];
	let step = 0;
</script>

<svelte:window onclick={H('w', false)} />
<output><div onclick={H('d', false)}><section><span>{s}</span><b>b</b>{#if a % 2 === 0}<em onclick={H('e', f)}>e</em>{:else}<u>u</u>{/if}</section><p onclick={H('p', false)}>p</p></div></output>
<button onclick={() => steps[step++]()}>next</button>
