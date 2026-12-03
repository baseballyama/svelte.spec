<script>
	import Child from './Child.svelte';
	let a = $state(9);
	let b = $state(0);
	let s = $state('b');
	let f = $state(true);
	let xs = $state([]);
	let os = $state([]);
	let o = $state(null);
	let tag = $state('section');
	// the handler H(label, stop) of the model (formal/lean/SvelteRender/Tiny.lean)
	const H = (label, stop) => (e) => {
		console.log(label);
		if (stop) e.stopPropagation();
	};
	const steps = [
		() => { a = 7; os = [{ id: 5, t: 'a' }]; o = { id: 3, t: 'a' }; tag = null; },
		() => { f = false; xs = [6, 2, 5]; os = [{ id: 5, t: 'a' }, { id: 9, t: 'n' }]; },
	];
	let step = 0;
</script>

<svelte:window onclick={H('w', false)} /><svelte:document onclick={H('doc', a > 4)} /><svelte:body onclick={H('body', false)} />
<output><div onclick={H('d', a > 4)}><section onclick={H('c', false)}><span onclick={H('s', a > 4)}>{xs.length % 2 === 0}</span><b>b</b>{#each xs as x}<i onclick={H('i' + x, x % 2 === 0)}>{x}</i>{/each}</section><p onclick={H('p', f)}>p</p>{#if f}<Child l="ka" />{/if}<Child l="kb" /></div></output>
<button onclick={() => steps[step++]()}>next</button>
