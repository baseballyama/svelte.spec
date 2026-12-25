<script>
	let { ...rest } = $props();
</script>

{String(() => rest[$$slots])}
