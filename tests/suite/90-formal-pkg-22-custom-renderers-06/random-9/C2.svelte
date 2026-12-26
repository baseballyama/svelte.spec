<script>
	import { enter } from './record.js';
	import C3 from './C3.svelte';
	import EnterDom from './EnterDom.svelte';
	let { p, q } = $props();
	enter("component C2");
</script>
<C3 q={p}><EnterDom what="snippet children of C2" />y</C3>{@render q?.()}
