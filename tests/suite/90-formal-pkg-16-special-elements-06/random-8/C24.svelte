<script>
	let { s } = $props();
</script>

{#if s.v1}
	<p title="n38"></p>
{:else}
	<p title="n39"></p>
{/if}
{#key s.v4}
	<p title="n40"></p>
{/key}
