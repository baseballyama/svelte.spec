<script>
	const values = [true, 1, 'x', {}, [], -1, false, 0, '', null, undefined, NaN, 0n];
</script>

{#each values as value, i}
	<div class:c={value}></div>
{/each}
