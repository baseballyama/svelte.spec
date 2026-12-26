<script>
	let { s } = $props();
</script>

{#each [...s.v2] as k (k)}
	<p title="n35"></p>
{/each}
{#if s.v0}
	<p title="n36"></p>
{/if}
