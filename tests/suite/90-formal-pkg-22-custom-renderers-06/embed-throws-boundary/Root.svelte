<script>
	import { enter, handled } from './record.js';
	import EnterDom from './EnterDom.svelte';
	import X from './X.svelte';
	enter("component Root");
</script>
<svelte:boundary failed={outer} onerror={handled("outer")}><p><svelte:boundary failed={inner} onerror={handled("inner")}>content<X />more</svelte:boundary></p></svelte:boundary>{#snippet outer()}<EnterDom what="snippet outer of Root" />outer{/snippet}{#snippet inner()}<EnterDom what="snippet inner of Root" /><i>inner</i>{/snippet}
