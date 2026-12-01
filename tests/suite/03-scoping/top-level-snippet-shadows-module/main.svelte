<script module>
	let greet = 'module';
</script>

{#snippet greet()}
	<p>snippet</p>
{/snippet}

{@render greet()}
