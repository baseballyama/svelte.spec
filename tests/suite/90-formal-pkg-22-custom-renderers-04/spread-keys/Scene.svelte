<svelte:options customRenderer="./a.js" />
<script>
	import { state } from './state.svelte.js';
	let v = $derived(state.v);
	let o = $derived(state.o);
</script>
<box {...o}></box><box ONfoo="1" On="2" oNx={v} {...o}></box><svelte:element this={"dyn"} {...o} OnA={v}></svelte:element>
