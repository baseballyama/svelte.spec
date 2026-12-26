<svelte:options customRenderer="./e.js" />
<script>
	import { enter, handled } from './record.js';
	import EnterE from './EnterE.svelte';
	let { children } = $props();
	enter("component E");
</script>
<svelte:boundary failed={own} onerror={handled("of E")}><box>{@render children?.()}</box></svelte:boundary>{#snippet own()}<EnterE what="snippet own of E" /><own></own>{/snippet}
