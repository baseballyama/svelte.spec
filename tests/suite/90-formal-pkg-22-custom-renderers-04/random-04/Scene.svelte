<svelte:options customRenderer="./a.js" />
<script>
	import Dom from './Dom.svelte';
	import { state } from './state.svelte.js';
	let v = $derived(state.v);
	let w = $derived(state.w);
	let c = $derived(state.c);
	let s = $derived(state.s);
	let o = $derived(state.o);
	let xs = $derived(state.xs);
</script>
<leaf style:x={w} /><box class={[c, "l"]} style={s} class:m={v} class:k={w} style:x={v}><g class="k" class:m={v} t={v}><Dom --a={v} --b="u{w}"><leaf class:m={w} style:x={w} /></Dom><svg>t<leaf style="x: 1" class:k={w} style:x={v} style:--q|important="z{w}" />{w}</svg></g><leaf style="x: 1" class:m={v} style:x={v} /></box>
<style>.k { x: y } dyn { x: y }</style>
