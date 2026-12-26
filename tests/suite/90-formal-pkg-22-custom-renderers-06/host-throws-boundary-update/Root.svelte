<svelte:options customRenderer="./a.js" />
<script>
	import { enter, handled } from './record.js';
	import Dom from './Dom.svelte';
	import EnterA from './EnterA.svelte';
	import { state } from './state.svelte.js';
	enter("component Root");
</script>
1<svelte:boundary failed={outer} onerror={handled("outer")}><box><svelte:boundary><row>{#if state.later}<Dom />{/if}</row></svelte:boundary></box></svelte:boundary>2{#snippet outer()}<EnterA what="snippet outer of Root" /><failed></failed>{/snippet}
