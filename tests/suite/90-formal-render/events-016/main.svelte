<script>
	import Child from './Child.svelte';
	let a = $state(4);
	let b = $state(0);
	let s = $state('x y');
	let f = $state(true);
	let xs = $state([6, 3, 5, 4]);
	let os = $state([{ id: 1, t: 'b' }]);
	let o = $state({ id: 6, t: 'b' });
	let tag = $state(null);
	// the handler H(label, stop) of the model (formal/lean/SvelteRender/Tiny.lean)
	const H = (label, stop) => (e) => {
		console.log(label);
		if (stop) e.stopPropagation();
	};
	const steps = [
		() => { a = 3; b = 8; xs = [6, 7]; os = [{ id: 4, t: 'a' }, { id: 1, t: 'x y' }]; o = { id: 3, t: 'q' }; },
		() => { a = 5; b = 5; s = 'cd'; os = [{ id: 4, t: 'a' }]; o = { id: 3, t: 'cd' }; tag = 'span'; },
	];
	let step = 0;
</script>

<svelte:window onclick={H('w', false)} /><svelte:document onclick={H('doc', false)} />
<output><div onclick={H('d', false)}><section><span onclick={H('s', a > 4)}>{f}</span><b>b</b>{#if f}<em onclick={H('e', f)}>e</em>{:else}<u>u</u>{/if}</section><p onclick={H('p', a > 4)}>p</p>{#if f}<Child l="ka" />{/if}<Child l="kb" /></div></output>
<button onclick={() => steps[step++]()}>next</button>
