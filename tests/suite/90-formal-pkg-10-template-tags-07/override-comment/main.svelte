<script>
	import Slots from './Slots.svelte';
	import Self from './Self.svelte';
</script><output><Slots><!-- c -->{#snippet children()}block{/snippet}</Slots><Slots> {#snippet children()}block{/snippet} </Slots><Slots><!-- c -->{#snippet children()}block{/snippet}{#snippet head()}head{/snippet}</Slots><svelte:component this={Slots}>{#snippet children()}block{/snippet}<!-- c --></svelte:component><Self /></output>