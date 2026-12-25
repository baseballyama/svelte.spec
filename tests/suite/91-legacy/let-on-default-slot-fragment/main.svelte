<script>
	import Child from './Child.svelte';
</script>

<Child><svelte:fragment slot="default" let:v><i>{v}</i></svelte:fragment></Child>
