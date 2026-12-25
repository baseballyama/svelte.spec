<svelte:options customRenderer="./a.js" />
<script>
	import Same from './Same.svelte';
	import Dom from './Dom.svelte';
	import { state } from './state.svelte.js';
	let v = $derived(state.v);
	let w = $derived(state.w);
	let c = $derived(state.c);
	let s = $derived(state.s);
	let o = $derived(state.o);
	let xs = $derived(state.xs);
</script>
<a-b style="y: 1; x: k{w}"><Same p={w} --a={w}><viewBox style="y: 1; x: k{w}" style:x={w}><leaf class="m {c}" style:x={w} style:--q|important="z{w}" /><leaf style="y: 1; x: k{w}" /></viewBox></Same></a-b><a-b class:k={w} style:x={v} t={v}>{v}<math {...o} style:--q|important="z{w}"><svelte:element this={'dyn'} {...o} style="x: 1"><leaf class="k" {...o} style:--q|important="z{w}" />tt</svelte:element>{#each xs as n7 (n7)}{v}{v}<leaf class={[c, "l"]} class:m={w} t={w} />{/each}{#if w}tt{:else}t{/if}</math></a-b><svelte:element this={'dyn'} {...o} class:k={w} style:x={w} t={v}>{w}</svelte:element><svg {...o} style="x: 1" class:k={v} style:x={v}><viewBox class={[c, "l"]} style="y: 1; x: k{w}" class:m={w} style:--q|important="z{w}"><Dom --b="u{w}"><leaf class="k" style="x: 1" class:m={w} style:--q|important="z{w}" t={w} /><leaf />{w}</Dom></viewBox></svg>
<style>[class] { x: y }</style>
