<script>
	import Child from './Child.svelte';
	const o = {"children":1,"b":1};
</script>

<Child {...o}>{#snippet children(x)}{x}{/snippet}</Child>
