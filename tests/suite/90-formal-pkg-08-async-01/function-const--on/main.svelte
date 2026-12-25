<script>
	const p = Promise.resolve(1);
	
</script>

{#if p}{@const f = async () => await p}<p>{typeof f}</p>{/if}
