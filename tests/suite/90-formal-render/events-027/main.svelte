<script>
	import Child from './Child.svelte';
	let a = $state(8);
	let b = $state(3);
	let s = $state('a');
	let f = $state(false);
	let xs = $state([]);
	let os = $state([{ id: 4, t: 'a' }]);
	let o = $state({ id: 5, t: 'x y' });
	let tag = $state('svg');
	// the handler H(label, stop) of the model (formal/lean/SvelteRender/Tiny.lean)
	const H = (label, stop) => (e) => {
		console.log(label);
		if (stop) e.stopPropagation();
	};
	const steps = [
		() => { b = 8; s = 'q'; f = true; xs = [3, 2, 6, 4]; o = null; tag = 'span'; },
		() => { b = 0; s = 'a'; f = false; xs = [2, 6, 3]; },
		() => { a = 7; f = true; xs = [7, 2]; os = [{ id: 9, t: 'n' }, { id: 4, t: 'q' }]; tag = 'b'; },
		() => { a = 1; b = 9; s = 'b'; os = []; },
	];
	let step = 0;
</script>

<svelte:window onclick={H('w', false)} /><svelte:document onclick={H('doc', f)} /><svelte:body onclick={H('body', false)} />
<output><div onclick={H('d', false)}><section><span onclick={H('s', true)}>{b % 3 > 3}</span><b>b</b>{#if b % 2 === 0}<em onclick={H('e', false)}>e</em>{:else}<u>u</u>{/if}</section><p onclick={f ? null : H('p', false)}>p</p>{#if f}<Child l="ka" />{/if}<Child l="kb" /></div></output>
<button onclick={() => steps[step++]()}>next</button>
