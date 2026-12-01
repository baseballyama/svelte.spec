<script>
	import Child from './Child.svelte';
</script>

<Child>
	<div slot="x">a</div>
	{#snippet children()}b{/snippet}
</Child>
