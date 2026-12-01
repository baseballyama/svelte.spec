<script>
	import X from './X.svelte';
</script>

<X let:entry>
	{#snippet foo()}a{/snippet}
</X>
