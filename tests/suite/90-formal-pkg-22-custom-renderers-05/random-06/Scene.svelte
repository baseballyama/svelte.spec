<svelte:options customRenderer="./a.js" />
<script>
	import Other from './Other.svelte';
	import Dom from './Dom.svelte';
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
{#key k}{#each xs as x (x)}<Dom p={h} q={o}><leaf {...w} onPing={v ? h : null} {@attach g}></leaf><leaf onclickcapture={v ? h : null} {...w} {@attach g}></leaf></Dom>{/each}{/key}{#if v}{#each xs as x (x)}<leaf></leaf>{/each}<Other p={h} q={o}><leaf onPing={h} {...w} {...w} {@attach f}></leaf></Other>{:else}<svelte:element this={t} onping={k} onclick={k} onPing={h} {@attach f}><leaf onPing={k}></leaf><leaf onclick={k} onPing={k} {...o}></leaf></svelte:element>{/if}
