<script>
	let { a = $bindable() } = $props();
	const copy = a;
</script>

<p>{copy}</p>
