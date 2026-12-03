<script>
	import Child from './Child.svelte';
	let a = $state(4);
	let b = $state(1);
	let s = $state('x y');
	let f = $state(true);
	let xs = $state([5]);
	let os = $state([{ id: 6, t: 'q' }, { id: 3, t: 'b' }, { id: 4, t: 'b' }, { id: 1, t: 'cd' }, { id: 2, t: 'b' }]);
	let o = $state({ id: 9, t: 'b' });
	let tag = $state('div');
	// the handler H(label, stop) of the model (formal/lean/SvelteRender/Tiny.lean)
	const H = (label, stop) => (e) => {
		console.log(label);
		if (stop) e.stopPropagation();
	};
	const steps = [
		() => { a = 9; os = [{ id: 6, t: 'q' }, { id: 4, t: 'b' }, { id: 3, t: 'a' }]; o = { id: 4, t: 'b' }; },
		() => { a = 7; b = 6; s = 'cd'; xs = [2, 6, 3]; os = [{ id: 9, t: 'n' }, { id: 6, t: 'q' }]; tag = null; },
		() => { a = 2; xs = [2, 6]; os = [{ id: 6, t: 'q' }, { id: 9, t: 'n' }]; },
	];
	let step = 0;
</script>

<svelte:window onclick={H('w', false)} /><svelte:body onclick={H('body', true)} />
<output><div onclick={H('d', true)}><section onclick={H('c', f)}><span onclick={H('s', f)}>{a * 2}</span><b>b</b>{#each xs as x}<i onclick={H('i' + x, x % 2 === 0)}>{x}</i>{/each}</section><p onclick={f ? null : H('p', true)}>p</p>{#if f}<Child l="ka" />{/if}<Child l="kb" /></div></output>
<button onclick={() => steps[step++]()}>next</button>
