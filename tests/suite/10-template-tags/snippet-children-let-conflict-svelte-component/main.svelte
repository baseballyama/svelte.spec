<script>
	import X from './X.svelte';
</script>

<svelte:component this={X} let:entry>
	{#snippet children()}a{/snippet}
</svelte:component>
