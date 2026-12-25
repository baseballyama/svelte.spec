<script>
	import Child from './Child.svelte';
</script>

<Child>{@const a = 1}{#snippet s()}<Child bind:value={a} />{/snippet}</Child>
