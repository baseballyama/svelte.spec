<script>
	import { enter } from './record.js';
	import C2 from './C2.svelte';
	import C3 from './C3.svelte';
	import EnterDom from './EnterDom.svelte';
	let { q, children } = $props();
	function plain() {}
	enter("component C0");
</script>
<svelte:boundary><box>{#snippet s0()}<EnterDom what="snippet s0 of C0" /><C2 p={plain} q={q} /><C2 p={0} /><C2><EnterDom what="snippet children of C0" />t</C2>{/snippet}<C3 /><cell>x{@render s0?.()}</cell></box>{@render children?.()}</svelte:boundary>
