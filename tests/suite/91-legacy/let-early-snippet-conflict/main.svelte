<script>
	import Child from './Child.svelte';
</script>

<Child let:x>{#snippet children()}a{/snippet}</Child>
