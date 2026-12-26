<script>
	const p = Promise.resolve(1);
</script>

{#if p}<p title={await p}>x</p>{/if}
