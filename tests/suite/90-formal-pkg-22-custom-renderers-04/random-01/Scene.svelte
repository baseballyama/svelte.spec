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
<Other --a="2"><leaf style="x: 1" style:--q|important="z{w}" t={w} /><Dom --b="u{w}">{#each xs as n3 (n3)}<leaf style="y: 1; x: k{w}" />{/each}</Dom></Other><Same p={v} --a={v}>{v}<Same --b="u{w}"><Other --a="2"><leaf class={[c, "l"]} /><leaf class="k" style="y: 1; x: k{w}" />t</Other>{#each xs as n7 (n7)}{v}t{/each}</Same><box {...o} style={s} class:m={v} style:x={w}><g class={c} style={s}><leaf class="k" class:m={w} class:k={w} style:x={v} /><leaf class:m={v} style:x={w} style:--q|important="z{w}" /></g><viewBox class={[c, "l"]} class:m={w} t={v}>t{v}</viewBox><leaf class="m {c}" {...o} style="x: 1" class:m={v} style:x={v} /></box></Same>
<style>box leaf { x: y } g > * { x: y }</style>
