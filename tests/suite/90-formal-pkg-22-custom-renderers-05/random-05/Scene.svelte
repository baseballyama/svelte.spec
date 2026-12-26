<svelte:options customRenderer="./a.js" />
<script>
	import Same from './Same.svelte';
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
{#if v}<Dom p={h} q={w}>{#key k}<leaf {...o}></leaf><leaf onclick={h} onclickcapture={v ? h : null} onPing={h}></leaf>{/key}{#if v}<leaf onclick={k} {@attach g}></leaf><leaf onPing={k}></leaf>{:else}<leaf {...o}></leaf>{/if}</Dom>{:else}<Same p={h} q={o}>{#each xs as x (x)}<leaf {...w} onclick={h} onclickcapture={k}></leaf><leaf onping={h} onclick={v && k}></leaf>{/each}</Same><box onclickcapture={h} {...o}><Same p={k} q={o}><leaf onPing={v && k}></leaf><leaf onclick={v && k}></leaf></Same></box>{/if}<box onclick={v && k} onclickcapture={h}><Dom p={k} q={w}><leaf {...o} onping={h} onclick={v ? h : null} onclickcapture={h} onPing={k} {...w}></leaf><leaf onclick={k}></leaf></Dom></box>
