<script>
	let { s } = $props();
</script>

{#if s.v1}
	{#if s.v0}
		<p title="n50"></p>
	{:else}
		<p title="n51"></p>
		<p title="n52"></p>
	{/if}
{/if}
