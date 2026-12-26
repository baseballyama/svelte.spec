<script>
	import { enter, handled } from './record.js';
	import Bad from './Bad.svelte';
	import EnterDom from './EnterDom.svelte';
	enter("component Root");
</script>
<svelte:boundary failed={failed} onerror={handled("outer")}>1<svelte:boundary onerror={handled("inner")}>x<p><svelte:boundary><svelte:boundary failed={0}>y<Bad /></svelte:boundary></svelte:boundary>z</p></svelte:boundary>2</svelte:boundary>{#snippet failed()}<EnterDom what="snippet failed of Root" />failed{/snippet}
