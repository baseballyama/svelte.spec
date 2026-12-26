<script>
	import { enter, handled } from './record.js';
	import E from './E.svelte';
	import EnterDom from './EnterDom.svelte';
	enter("component Root");
</script>
<svelte:boundary failed={outer} onerror={handled("outer")}><p><E><EnterDom what="snippet children of Root" />dom</E></p></svelte:boundary>{#snippet outer()}<EnterDom what="snippet outer of Root" />outer{/snippet}
