<script>
	let q = $state(1);
</script>

{#await {}}a{:catch { a = $props.id() }}{a}{/await}
