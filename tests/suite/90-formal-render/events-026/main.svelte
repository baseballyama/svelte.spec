<script>
	import Child from './Child.svelte';
	let a = $state(1);
	let b = $state(2);
	let s = $state('b');
	let f = $state(false);
	let xs = $state([3, 6, 4]);
	let os = $state([]);
	let o = $state({ id: 4, t: 'q' });
	let tag = $state(null);
	// the handler H(label, stop) of the model (formal/lean/SvelteRender/Tiny.lean)
	const H = (label, stop) => (e) => {
		console.log(label);
		if (stop) e.stopPropagation();
	};
	const steps = [
		() => { s = 'x y'; f = true; xs = [7, 6, 4, 3]; },
		() => { a = 3; b = 6; f = false; xs = [4, 6, 1]; o = { id: 8, t: 'a' }; },
		() => { a = 1; b = 4; s = 'cd'; os = [{ id: 2, t: 'x y' }, { id: 1, t: 'b' }, { id: 6, t: 'b' }, { id: 4, t: 'b' }]; o = { id: 6, t: 'b' }; tag = 'svg'; },
		() => { s = 'q'; f = true; xs = [6, 4, 1]; os = [{ id: 2, t: 'x y' }]; o = { id: 8, t: 'q' }; },
	];
	let step = 0;
</script>

<svelte:window onclick={H('w', false)} /><svelte:body onclick={H('body', false)} />
<output><div onclick={H('d', true)}><section><span onclick={H('s', false)}>{b * 2}</span><b>b</b>{#each xs as x}<i onclick={H('i' + x, x % 2 === 0)}>{x}</i>{/each}</section><p onclick={f ? null : H('p', false)}>p</p>{#if f}<Child l="ka" />{/if}<Child l="kb" /></div></output>
<button onclick={() => steps[step++]()}>next</button>
