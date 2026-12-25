<svelte:options customRenderer="./a.js" />
<script>
	import Other from './Other.svelte';
	import Dom from './Dom.svelte';
	import { state } from './state.svelte.js';
	let v = $derived(state.v);
	let w = $derived(state.w);
	let c = $derived(state.c);
	let s = $derived(state.s);
	let o = $derived(state.o);
	let xs = $derived(state.xs);
</script>
{#each xs as n1 (n1)}<svelte:element this={'dyn'} style={s}><leaf class:m={v} class:k={w} style:x={w} style:--q|important="z{w}" t={v} /></svelte:element><svg class={[c, "l"]} {...o} class:m={v}><Dom p={v} --a="2">t{w}</Dom><g class="k"><leaf class={[c, "l"]} />{w}</g><leaf class:m={w} /></svg>{/each}<Dom p={v} --a="2"><Other --b="u{w}">{#each xs as n8 (n8)}t{/each}<svelte:element this={'dyn'} class="m {c}" style:x={v}><leaf class="m {c}" class:m={w} style:x={w} style:--q|important="z{w}" />t</svelte:element></Other><viewBox class={[c, "l"]} style="x: 1" style:x={w}>{#if v}<leaf style={s} class:m={v} class:k={v} style:x={w} t={v} />{:else}<leaf style:x={v} style:--q|important="z{w}" />{v}{/if}<a-b class={[c, "l"]} {...o} class:m={v} class:k={v}>{w}t</a-b></viewBox></Dom>
<style>in-A, leaf { z: y } .l.m { x: y }</style>
