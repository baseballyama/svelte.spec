<script>
	import Slots from './Slots.svelte';
</script><output><Slots>  {#snippet children()}block{/snippet}</Slots><Slots>{#snippet children()}block{/snippet}</Slots><Slots> {#snippet head()}head{/snippet}</Slots></output>