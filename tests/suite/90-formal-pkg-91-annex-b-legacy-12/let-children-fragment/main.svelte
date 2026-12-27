<svelte:options runes={false} />

<script>
	import Child from './Child.svelte';
</script>

<Child><b slot="x">x</b><svelte:fragment let:v>{v}</svelte:fragment></Child>
