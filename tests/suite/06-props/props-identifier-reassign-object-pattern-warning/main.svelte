<script>
	let rest = $props();
	({ x: rest } = {});
</script>

<p>{JSON.stringify(rest)}</p>
