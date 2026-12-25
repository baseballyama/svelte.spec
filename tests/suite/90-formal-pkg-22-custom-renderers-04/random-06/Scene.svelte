<svelte:options customRenderer="./a.js" />
<script>
	import Same from './Same.svelte';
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
{#if w}{#if v}<a-b style="x: 1"><leaf class="m {c}" style={s} /><leaf class="m {c}" {...o} /></a-b><a-b>{w}</a-b>{:else}t{/if}{:else}<Other p={w} --b="u{w}"><svg class="m {c}" {...{ class: c }} style="x: 1"><leaf style="x: 1" class:k={w} t={v} />{w}</svg><box class="k" {...{ class: c }} style="y: 1; x: k{w}" t={v}>{v}{w}</box></Other><svelte:element this={'dyn'} class:m={w}>t<leaf class={[c, "l"]} class:m={v} style:--q|important="z{w}" /><leaf class="k" {...o} class:k={v} t={v} /></svelte:element>{/if}<Dom p={w} --a={w}><Same p={v} --a={w} --b="u{w}"><svg class={c} style={s}>t<leaf class={[c, "l"]} {...o} /></svg></Same></Dom>
<style>box { x: y } .m { x: y }</style>
