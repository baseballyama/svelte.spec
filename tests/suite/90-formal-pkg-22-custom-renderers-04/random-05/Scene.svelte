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
t<viewBox class={[c, "l"]} style:x={w}>{#each xs as n2 (n2)}<g class={[c, "l"]} {...{ class: c }}>{w}{v}t</g><Same p={w} --a={n2} --b="u{w}">{v}{n2}</Same>{/each}{w}</viewBox><svelte:element this={'dyn'} {...o} style:x={v}><leaf class={c} /></svelte:element><Dom p={v} --b="u{w}" --a="2"><leaf class="m {c}" {...o} style:x={w} t={w} /><Dom --a={w} --b="u{w}">{#each xs as n8 (n8)}{v}<leaf class="m {c}" style:x={n8} />{/each}<svelte:element this={'dyn'} class={[c, "l"]}><leaf />{v}t</svelte:element><leaf class="m {c}" style="x: 1" /></Dom></Dom>
<style>in-A, leaf { z: y } .l.m { x: y }</style>
