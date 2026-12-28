<script>
	let n = $state(0);
	const bump = () => ++n;
</script>

{#if bump()}<p>{n}</p>{/if}
