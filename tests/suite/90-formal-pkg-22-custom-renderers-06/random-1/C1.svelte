<script>
	import { enter } from './record.js';
	import C4 from './C4.svelte';
	import EnterDom from './EnterDom.svelte';
	let { q, children } = $props();
	enter("component C1");
</script>
x<C4 p={q} q={children}><EnterDom what="snippet children of C1" />y</C4>
