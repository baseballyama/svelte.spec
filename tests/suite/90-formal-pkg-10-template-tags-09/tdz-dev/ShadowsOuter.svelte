<script>
	let n = $state(9);
</script>

{#snippet f(a = n, n = 1)}<i>{a}{n}</i>{/snippet}{@render f()}
