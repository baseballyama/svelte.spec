<script>
	let a = $state(2);
	let b = $state(4);
	let s = $state('cd');
	let f = $state(true);
	let xs = $state([4]);
	let os = $state([{ id: 3, t: 'a' }, { id: 4, t: 'cd' }, { id: 1, t: 'a' }]);
	let o = $state(null);
	let tag = $state('b');
	// the handler H(label, stop) of the model (formal/lean/SvelteRender/Tiny.lean)
	const H = (label, stop) => (e) => {
		console.log(label);
		if (stop) e.stopPropagation();
	};
	const steps = [
		() => { xs = [8, 7, 4]; os = [{ id: 4, t: 'cd' }, { id: 3, t: 'a' }, { id: 1, t: 'a' }]; tag = 'section'; },
		() => { a = 9; s = 'a'; xs = [7, 4, 8]; os = [{ id: 4, t: 'cd' }]; tag = 'svg'; },
	];
	let step = 0;
</script>

<svelte:window onclick={H('w', false)} />
<output><div onclick={H('d', false)}><section onclick={H('c', true)}><span onclick={H('s', false)}>{'m n'}</span><b>b</b>{#if !f}<em onclick={H('e', a > 4)}>e</em>{:else}<u>u</u>{/if}</section><p onclick={H('p', true)}>p</p></div></output>
<button onclick={() => steps[step++]()}>next</button>
