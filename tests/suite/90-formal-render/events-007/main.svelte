<script>
	let a = $state(4);
	let b = $state(3);
	let s = $state('cd');
	let f = $state(true);
	let xs = $state([4, 1, 2, 6]);
	let os = $state([{ id: 4, t: 'b' }, { id: 6, t: 'q' }, { id: 3, t: 'a' }]);
	let o = $state({ id: 9, t: 'a' });
	let tag = $state('span');
	// the handler H(label, stop) of the model (formal/lean/SvelteRender/Tiny.lean)
	const H = (label, stop) => (e) => {
		console.log(label);
		if (stop) e.stopPropagation();
	};
	const steps = [
		() => { a = 3; s = 'a'; xs = [7, 4, 8]; os = [{ id: 9, t: 'n' }, { id: 3, t: 'a' }, { id: 6, t: 'q' }, { id: 4, t: 'a' }]; o = { id: 9, t: 'q' }; },
		() => { a = 1; s = 'cd'; xs = [4, 7]; o = null; },
	];
	let step = 0;
</script>

<svelte:window onclick={H('w', false)} /><svelte:body onclick={H('body', false)} />
<output><div onclick={H('d', a > 4)}><section onclick={H('c', false)}><span>{a * 2}</span><b>b</b>{#each xs as x}<i onclick={H('i' + x, x % 2 === 0)}>{x}</i>{/each}</section><p onclick={f ? null : H('p', true)}>p</p></div></output>
<button onclick={() => steps[step++]()}>next</button>
