<script>
	let open = true;
</script>

<button on:click={() => (open = !open)}>toggle</button>
{#if open}<div><slot /></div>{/if}
