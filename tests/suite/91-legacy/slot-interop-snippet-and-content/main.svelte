<script>
	import Child from './Child.svelte';
</script>

<Child>
	{#snippet item(props)}snippet {props.x}{/snippet}
	<b slot="item" let:x>content {x}</b>
</Child>
<Child>
	<b slot="item" let:x>content {x}</b>
	{#snippet item(props)}snippet {props.x}{/snippet}
</Child>
