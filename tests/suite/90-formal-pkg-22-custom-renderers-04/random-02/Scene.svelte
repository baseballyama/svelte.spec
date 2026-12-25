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
<leaf class:m={v} style:x={v} style:--q|important="z{w}" /><box class="k" class:m={v} style:x={v}><Same p={w} --a="2"><viewBox class={[c, "l"]} {...o} style="y: 1; x: k{w}"><leaf class={c} t={v} />{v}</viewBox><viewBox style:--q|important="z{w}"><leaf {...o} style={s} style:--q|important="z{w}" /></viewBox></Same><svg class={[c, "l"]} {...{ class: c }} style={s} class:m={w} style:--q|important="z{w}"><Same p={w} --a={v} --b="u{w}">t<leaf class={c} style={s} class:k={v} t={v} /></Same><Same --a={v}>t</Same><Dom --b="u{w}">{v}</Dom></svg><box style={s}>{#each xs as n10 (n10)}{v}{n10}{v}{/each}<leaf /></box></box>t{v}
<style>in-A, leaf { z: y } .l.m { x: y }</style>
