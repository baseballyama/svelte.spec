<script>
	import Child from './Child.svelte';
	let a = $state(7);
	let b = $state(0);
	let s = $state('a');
	let f = $state(false);
	let xs = $state([1, 3, 5]);
	let os = $state([{ id: 1, t: 'x y' }]);
	let o = $state(null);
	let tag = $state('div');
	// the handler H(label, stop) of the model (formal/lean/SvelteRender/Tiny.lean)
	const H = (label, stop) => (e) => {
		console.log(label);
		if (stop) e.stopPropagation();
	};
	const steps = [
		() => { xs = [8, 7, 1, 3]; os = [{ id: 9, t: 'n' }, { id: 1, t: 'x y' }]; },
		() => { a = 0; b = 6; s = 'b'; f = true; xs = [8]; tag = 'span'; },
		() => { s = 'q'; f = false; xs = [8, 7]; os = [{ id: 1, t: 'cd' }, { id: 9, t: 'x y' }]; tag = 'b'; },
		() => { s = 'b'; f = true; os = [{ id: 1, t: 'cd' }]; o = { id: 5, t: 'cd' }; tag = null; },
	];
	let step = 0;
</script>

<svelte:window onclick={H('w', false)} /><svelte:document onclick={H('doc', false)} /><svelte:body onclick={H('body', false)} />
<output><div onclick={H('d', false)}><section onclick={H('c', false)}><span onclick={H('s', a > 4)}>{a * 2 > 4 ? 'big' : 'small'}</span><b>b</b>{#if b > 6}<em onclick={H('e', false)}>e</em>{:else}<u>u</u>{/if}</section><p onclick={H('p', f)}>p</p>{#if f}<Child l="ka" />{/if}<Child l="kb" /></div></output>
<button onclick={() => steps[step++]()}>next</button>
