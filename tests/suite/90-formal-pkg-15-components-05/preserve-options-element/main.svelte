<svelte:options preserveWhitespace={true} /><script>
	import Has from './Has.svelte';
	import Slots from './Slots.svelte';
</script><output><Has n="white space"> </Has><p>{#if true}<Has n="nested">
</Has>{/if}</p><Has n="empty"></Has><Slots> {#snippet children()}block{/snippet}</Slots></output>