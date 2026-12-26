<script>
	let n = $state(1);
</script>

{#snippet a()}x{/snippet}<p>{n} is {n === 1 ? a : n}!</p>
