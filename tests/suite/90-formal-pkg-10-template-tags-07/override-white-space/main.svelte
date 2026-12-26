<script>
	import Slots from './Slots.svelte';
	import Self from './Self.svelte';
</script><output><svelte:component this={Slots}>  {#snippet children()}block{/snippet}</svelte:component><svelte:component this={Slots}><!-- c -->{#snippet children()}block{/snippet}</svelte:component><Self /></output>