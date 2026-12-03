<script>
	import Child from './Child.svelte';
	let a = $state(2);
	let b = $state(8);
	let s = $state('cd');
	let f = $state(true);
	let xs = $state([2]);
	let os = $state([{ id: 1, t: 'cd' }, { id: 4, t: 'x y' }]);
	let o = $state({ id: 6, t: 'b' });
	let tag = $state('svg');
	// the handler H(label, stop) of the model (formal/lean/SvelteRender/Tiny.lean)
	const H = (label, stop) => (e) => {
		console.log(label);
		if (stop) e.stopPropagation();
	};
	const steps = [
		() => { a = 1; s = 'x y'; xs = [8, 7, 2]; os = [{ id: 1, t: 'b' }]; o = { id: 9, t: 'cd' }; },
		() => { a = 7; xs = [7, 8]; os = [{ id: 9, t: 'n' }, { id: 1, t: 'b' }]; o = { id: 4, t: 'b' }; },
		() => { b = 4; s = 'q'; os = []; o = { id: 9, t: 'b' }; tag = null; },
	];
	let step = 0;
</script>

<svelte:window onclick={H('w', false)} /><svelte:document onclick={H('doc', a > 4)} />
<output><div onclick={H('d', false)}><section><span>{s}</span><b>b</b>{#each xs as x}<i onclick={H('i' + x, x % 2 === 0)}>{x}</i>{/each}</section><p onclick={H('p', a > 4)}>p</p>{#if f}<Child l="ka" />{/if}<Child l="kb" /></div></output>
<button onclick={() => steps[step++]()}>next</button>
