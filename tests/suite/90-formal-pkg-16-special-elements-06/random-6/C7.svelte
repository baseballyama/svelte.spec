<script>
	let { s } = $props();
</script>

{#if s.v0}
	{#each [...s.v3] as k (k)}
		<p title="n9"></p>
		<p title="n10"></p>
	{/each}
	{#each [...s.v2] as k (k)}
		<p title="n11"></p>
	{/each}
{:else}
	<div title="n12">
		<p title="n13"></p>
		<p title="n14"></p>
	</div>
{/if}
