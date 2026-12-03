<script>
	let open = false;
</script>

<div on:click={() => (open = !open)}>
	<slot name="target" {open} />
	{#if open}
		<slot name="content" />
	{/if}
</div>
