<script>
	import Child from './Child.svelte';
	let a = $state(0);
	let b = $state(5);
	let s = $state('cd');
	let f = $state(false);
	let xs = $state([2, 6, 1]);
	let os = $state([{ id: 5, t: 'q' }, { id: 1, t: 'a' }, { id: 2, t: 'cd' }, { id: 3, t: 'b' }]);
	let o = $state({ id: 5, t: 'b' });
	let tag = $state(null);
	// the handler H(label, stop) of the model (formal/lean/SvelteRender/Tiny.lean)
	const H = (label, stop) => (e) => {
		console.log(label);
		if (stop) e.stopPropagation();
	};
	const steps = [
		() => { os = [{ id: 5, t: 'q' }, { id: 1, t: 'cd' }]; tag = 'div'; },
		() => { s = 'a'; xs = [1, 6, 2]; o = { id: 6, t: 'q' }; tag = 'section'; },
	];
	let step = 0;
</script>

<svelte:window onclick={H('w', false)} /><svelte:body onclick={H('body', false)} />
<output><div onclick={H('d', true)}><section><span>{b * 2 % 2 === 0}</span><b>b</b>{#each xs as x}<i onclick={H('i' + x, x % 2 === 0)}>{x}</i>{/each}</section><p onclick={H('p', false)}>p</p>{#if f}<Child l="ka" />{/if}<Child l="kb" /></div></output>
<button onclick={() => steps[step++]()}>next</button>
