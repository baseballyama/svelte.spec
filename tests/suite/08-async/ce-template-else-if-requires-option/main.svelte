<script>
	let a = $state(false);
</script>

{#if a}
	<p>a</p>
{:else if await Promise.resolve(true)}
	<p>b</p>
{/if}
