<script module>
	export { a };
</script>

<div>
	{#snippet a()}text{/snippet}
	{@render a()}
</div>
