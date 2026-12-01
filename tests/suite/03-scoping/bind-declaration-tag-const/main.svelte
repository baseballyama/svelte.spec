<script>
	let x = $state('x');
</script>

{#if x}
	{const c = x}
	<input bind:value={c} />
{/if}
