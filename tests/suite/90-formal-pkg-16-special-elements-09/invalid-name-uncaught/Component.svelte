<script>
	let tag = 'a>';
	let show = true;
</script>

<p>{#if show}<svelte:element this={tag}>t</svelte:element>{/if}</p>
