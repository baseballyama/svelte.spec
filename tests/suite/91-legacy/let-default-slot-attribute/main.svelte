<script>
	import Child from './Child.svelte';
</script>

<Child let:v><p slot="default">{v}</p></Child>
