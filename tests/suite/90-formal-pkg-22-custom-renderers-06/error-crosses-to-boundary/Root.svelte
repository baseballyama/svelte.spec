<script>
	import { enter, handled } from './record.js';
	import A from './A.svelte';
	import EnterDom from './EnterDom.svelte';
	enter("component Root");
</script>
<svelte:boundary failed={failed} onerror={handled("outer")}><A /></svelte:boundary>{#snippet failed()}<EnterDom what="snippet failed of Root" /><p>failed</p>{/snippet}
