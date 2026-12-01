<script>
	import Child from './Child.svelte';
</script>

<Child><p slot="x" let:a let:name>{a} {typeof name}</p></Child>
