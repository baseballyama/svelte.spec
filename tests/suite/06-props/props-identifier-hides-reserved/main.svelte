<script>
	import Child from './Child.svelte';
</script>

<Child a="b" onclick={() => {}}>
	<div slot="foo">foo</div>
</Child>
