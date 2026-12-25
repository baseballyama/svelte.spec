<svelte:options customRenderer="./a.js" />
<script>
	import { state } from './state.svelte.js';
	let v = $derived(state.v);
	let w = $derived(state.w);
	let o = $derived(state.o);
</script>
<box a="1" {...o} b={v} {...w}></box><box {...o} class="k" {...w} style="s: t"></box><box {...w} {...o}></box>
