<script>
	import Child from './Child.svelte';
	import Inner from './Inner.svelte';
</script>

<Child>
	<Inner slot="foo" />
	<Inner slot="foo" />
</Child>
