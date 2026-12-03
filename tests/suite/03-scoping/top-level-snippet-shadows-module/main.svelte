<script module>
	let greet = 'module';
	function from_module() {
		return typeof greet;
	}
</script>

{#snippet greet()}
	<p>snippet</p>
{/snippet}

{@render greet()}
<b>{from_module()}</b>
