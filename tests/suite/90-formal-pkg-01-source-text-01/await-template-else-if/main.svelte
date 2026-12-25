<script>
	let x = 0, y;
	$: y = x;
</script>

{#if x}a{:else if await x}b{/if}
