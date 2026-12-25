<script>
	function fail() {
		throw new Error('x');
	}
</script>

<div>
	<svelte:boundary>
		<p>{fail()}</p>

		{#snippet failed()}
			<span class="failed">failed</span>
		{/snippet}
	</svelte:boundary>
</div>

<style>
	div .failed { color: red; }
</style>
