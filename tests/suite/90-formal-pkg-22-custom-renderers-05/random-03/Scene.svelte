<svelte:options customRenderer="./a.js" />
<script>
	import Same from './Same.svelte';
	import { state } from './state.svelte.js';
	let h = $derived(state.h);
	let k = $derived(state.k);
	let v = $derived(state.v);
	let o = $derived(state.o);
	let w = $derived(state.w);
	let f = $derived(state.f);
	let g = $derived(state.g);
	let t = $derived(state.t);
	let xs = $derived(state.xs);
</script>
{#each xs as x (x)}{#key k}<svelte:element this={t} onclick={k} use:g><leaf {...o} onping={v ? h : null} {...w}></leaf></svelte:element>{/key}{/each}<Same p={k} q={o}><svelte:element this={t} onclickcapture={h} onPing={v ? h : null} {...w}><leaf onping={h} onPing={v && k}></leaf></svelte:element>{#each xs as x (x)}<leaf onclickcapture={v && k} {@attach f}></leaf>{/each}</Same>
