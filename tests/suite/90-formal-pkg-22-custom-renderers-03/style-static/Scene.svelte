<svelte:options customRenderer="./renderer.js" />
<script>
	import { state } from './state.svelte.js';
	let v = $derived(state.v);
	let t = $derived(state.t);
	let o = $derived(state.o);
</script>
<box style="color: red"></box><box style=""></box><box style="  not a:style ;; " a={v}></box><box {...o} style=""></box><box style="b" {...o}></box><box style="x:y" class:on={v}></box><svelte:element this={t} style="COLOR:Red"></svelte:element><svelte:element this={t} style=""></svelte:element>
