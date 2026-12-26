<script>
	import { enter } from './record.js';
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';
	import C4 from './C4.svelte';
	import EnterDom from './EnterDom.svelte';
	let { q, children, p } = $props();
	enter("component C0");
</script>
<row><row><C4 p={q}><EnterDom what="snippet children of C0" /><C1 q={children} />x</C4><C1 /></row></row><C2 /><row><C4><EnterDom what="snippet children of C0" /><box>{@render p?.()}</box>{#if true}<C4 p={p}><EnterDom what="snippet children of C0" />t</C4>{/if}</C4></row>
