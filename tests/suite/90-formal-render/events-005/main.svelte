<script>
	let a = $state(3);
	let b = $state(7);
	let s = $state('q');
	let f = $state(false);
	let xs = $state([]);
	let os = $state([]);
	let o = $state({ id: 8, t: 'q' });
	let tag = $state('b');
	// the handler H(label, stop) of the model (formal/lean/SvelteRender/Tiny.lean)
	const H = (label, stop) => (e) => {
		console.log(label);
		if (stop) e.stopPropagation();
	};
	const steps = [
		() => { a = 9; o = { id: 3, t: 'q' }; tag = null; },
		() => { a = 5; o = { id: 3, t: 'b' }; tag = 'section'; },
		() => { b = 1; s = 'a'; o = { id: 7, t: 'q' }; tag = 'span'; },
	];
	let step = 0;
</script>

<svelte:window onclick={H('w', false)} /><svelte:document onclick={H('doc', false)} /><svelte:body onclick={H('body', true)} />
<output><div onclick={H('d', f)}><section><span onclick={H('s', a > 4)}>{b % 3 % 2 === 0}</span><b>b</b>{#if !f}<em onclick={H('e', false)}>e</em>{:else}<u>u</u>{/if}</section><p onclick={H('p', true)}>p</p></div></output>
<button onclick={() => steps[step++]()}>next</button>
