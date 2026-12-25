<script>
	const a = 'outer';
</script>

{#await {} then { x = a }}{@const a = 'inner'}<p>{x} {a}</p>{/await}
