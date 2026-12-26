<script>
	import Slots from './Slots.svelte';
</script><output><pre><b>{#if true}<Slots>  {#snippet children()}block{/snippet}</Slots>{/if}</b><svelte:component this={Slots}> {#snippet children()}block{/snippet}</svelte:component></pre><Slots>  {#snippet children()}block{/snippet}</Slots></output>