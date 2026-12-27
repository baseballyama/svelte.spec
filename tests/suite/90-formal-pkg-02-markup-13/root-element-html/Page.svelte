<script>
	import Child from './Child.svelte';
	let { tag } = $props();
</script><g></g><svelte:element this={tag}><rect></rect></svelte:element><Child><rect></rect><svelte:element this={tag} xmlns="http://www.w3.org/2000/svg"><rect></rect><foo></foo>{#if tag}<g></g>{/if}</svelte:element></Child>