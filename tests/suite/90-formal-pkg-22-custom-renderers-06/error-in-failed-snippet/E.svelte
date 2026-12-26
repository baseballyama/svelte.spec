<svelte:options customRenderer="./e.js" />
<script>
	import { enter, handled } from './record.js';
	import OopsE from './OopsE.svelte';
	let { children } = $props();
	enter("component E");
</script>
<svelte:boundary failed={children} onerror={handled("of E")}><OopsE message="first" /></svelte:boundary>
