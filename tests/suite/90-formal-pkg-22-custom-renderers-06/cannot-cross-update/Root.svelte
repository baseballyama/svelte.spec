<script>
	import { enter } from './record.js';
	import Bad from './Bad.svelte';
	import EnterDom from './EnterDom.svelte';
	import { state } from './state.svelte.js';
	enter("component Root");
</script>
<svelte:boundary failed={failed}><p>{#if state.first}<Bad />{/if}</p></svelte:boundary>{#if state.second}<Bad />{/if}{#snippet failed()}<EnterDom what="snippet failed of Root" />failed{/snippet}
