<svelte:options customRenderer="./a.js" />
<script>
	import { enter } from './record.js';
	import OopsA from './OopsA.svelte';
	import { state } from './state.svelte.js';
	let { f } = $props();
	enter("component A");
</script>
<box><svelte:boundary failed={f}>content<OopsA message="one" /></svelte:boundary></box><svelte:boundary failed={f}>more{#if state.later}<OopsA message="two" />{/if}</svelte:boundary>
