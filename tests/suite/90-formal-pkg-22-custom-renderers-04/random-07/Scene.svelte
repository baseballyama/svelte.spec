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
<leaf class={c} style:x={w} style:--q|important="z{w}" />{v}<box class:m={v}>{w}<math>{#if v}<leaf class="k" style:x={v} style:--q|important="z{w}" />{:else}t{v}<leaf class={c} style="y: 1; x: k{w}" class:k={v} />{/if}<Dom --b="u{w}"><leaf class="m {c}" style={s} /><leaf {...{ class: c }} style="x: 1" t={w} />t</Dom><Same p={v} --b="u{w}"><leaf class={c} style={s} t={w} />t<leaf /></Same></math><Same --a="2"><Same --a={w} --b="u{w}"><leaf class="m {c}" style="y: 1; x: k{w}" style:--q|important="z{w}" />{v}{w}</Same></Same></box><leaf class={[c, "l"]} style="y: 1; x: k{w}" style:--q|important="z{w}" />
<style>.k { x: y } dyn { x: y }</style>
