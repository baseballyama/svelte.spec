<script>
	let x = $state('x');
</script>

{#if x}
	{@const b = x}
	<input bind:value={b} />
{/if}
