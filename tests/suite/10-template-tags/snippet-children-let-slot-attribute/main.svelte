<script>
	import X from './X.svelte';
</script>

<X>
	<X slot="foo" let:entry>
		{#snippet children()}a{/snippet}
	</X>
</X>
