<svelte:options customRenderer="./a.js" />
<script>
	import Same from './Same.svelte';
	import Other from './Other.svelte';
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
<box onclickcapture={v && k} use:f><box {...w} {...w}><svelte:element this={t} {@attach f}><leaf {...w}></leaf><leaf onPing={h}></leaf></svelte:element></box></box><Same p={h} q={o}><Same p={k} q={o}>{#key k}<leaf onclick={h} onPing={v ? h : null}></leaf>{/key}</Same></Same><Other p={h} q={w}>{#if v}<leaf onping={k}></leaf><leaf onclickcapture={v ? h : null}></leaf>{:else}<leaf onclickcapture={h} {@attach g}></leaf>{/if}<Other p={h} q={w}><leaf onping={k}></leaf></Other></Other>
