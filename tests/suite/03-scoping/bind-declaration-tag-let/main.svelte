<script>
	let x = $state('x');
</script>

{#if x}
	{let c = $state('c')}
	<input bind:value={c} />
{/if}
