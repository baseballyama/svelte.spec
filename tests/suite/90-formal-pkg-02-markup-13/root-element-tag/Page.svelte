<script>
	import A from './A.svelte';
	import Child from './Child.svelte';
	let { tag } = $props();
</script><g></g><svelte:element this={tag}></svelte:element><Child><rect></rect>{#if tag}<svelte:element this={tag}></svelte:element>{/if}</Child><A {tag} />{#snippet s()}<g></g><svelte:element this={tag}></svelte:element>{/snippet}{@render s()}