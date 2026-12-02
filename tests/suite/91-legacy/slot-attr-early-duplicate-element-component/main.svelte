<script>
	import Child from './Child.svelte';
	import Inner from './Inner.svelte';
</script>

<Child>
	<p slot="foo">x</p>
	<Inner slot="foo" />
</Child>
