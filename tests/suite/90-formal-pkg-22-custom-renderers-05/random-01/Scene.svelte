<svelte:options customRenderer="./a.js" />
<script>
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
<svelte:element this={t} {...w} {...w}><svelte:element this={t} onping={v ? h : null} {...w} onclickcapture={h} onPing={k} {@attach g}>{#key k}<leaf onping={v && k}></leaf>{/key}</svelte:element></svelte:element><Other p={h} q={o}>{#if v}<leaf onclick={k} use:f></leaf><leaf onclickcapture={k} onPing={h} {...w} {...w} use:f></leaf>{:else}<leaf onclickcapture={k}></leaf><leaf onclickcapture={v ? h : null} {...w}></leaf>{/if}</Other>{#if v}<svelte:element this={t} {...w}><leaf onPing={v && k} {@attach f}></leaf><leaf onclickcapture={v ? h : null}></leaf></svelte:element>{:else}<box onclickcapture={k} {...o} {...w}><leaf {...o} onclick={k} onclickcapture={h}></leaf></box>{/if}
