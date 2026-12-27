<svelte:options runes={false} />

<script>
	import Child from './Child.svelte';
</script>

<Child><slot name="x" slot="x" let:v={w} v={'mid ' + w} /><svelte:fragment slot="y" let:v let:o><slot name="y" {v} {o} /></svelte:fragment><slot /></Child>
