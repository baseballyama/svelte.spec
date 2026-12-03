<script>
	import Child from './Child.svelte';
	let a = $state(7);
	let b = $state(7);
	let s = $state('q');
	let f = $state(false);
	let xs = $state([4, 2, 6, 3, 1]);
	let os = $state([{ id: 2, t: 'cd' }]);
	let o = $state(null);
	let tag = $state('span');
	// the handler H(label, stop) of the model (formal/lean/SvelteRender/Tiny.lean)
	const H = (label, stop) => (e) => {
		console.log(label);
		if (stop) e.stopPropagation();
	};
	const steps = [
		() => { a = 6; b = 9; s = 'b'; xs = [4, 8, 2, 6, 7]; },
		() => { xs = [7, 8, 4, 2, 6]; },
		() => { a = 2; f = true; xs = [7, 8, 4]; o = { id: 9, t: 'cd' }; tag = 'div'; },
	];
	let step = 0;
</script>

<svelte:window onclick={H('w', false)} /><svelte:body onclick={H('body', f)} />
<output><div onclick={H('d', false)}><section onclick={H('c', false)}><span>{f}</span><b>b</b>{#each xs as x (x)}<i onclick={H('i' + x, x % 2 === 0)}>{x}</i>{/each}</section><p onclick={H('p', f)}>p</p>{#if f}<Child l="ka" />{/if}<Child l="kb" /></div></output>
<button onclick={() => steps[step++]()}>next</button>
