<svelte:options customRenderer="./a.js" />
<script>
	import Same from './Same.svelte';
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
<box onclick={h}><box><Same p={h} q={w}><leaf {...w} onping={h} onclickcapture={h} onPing={h} use:g></leaf></Same>{#each xs as x (x)}<leaf {...o} onclick={h}></leaf>{/each}</box><box {...o} onclickcapture={v ? h : null} {...w}><box onPing={h}><leaf onclick={v ? h : null} onPing={v && k} use:f></leaf><leaf {...w} onclick={h} onPing={k}></leaf></box></box></box><Other p={k} q={w}>{#key k}<leaf onclick={h} {...w} {...w} {@attach f}></leaf><leaf onping={k} onclickcapture={v ? h : null} onPing={k}></leaf>{/key}</Other>
