<script>
	import X from './X.svelte';
</script>

<X let:entry>
	{#snippet children()}a{/snippet}
</X>
