<script>
	let { a = $bindable(), b = $bindable(0), c: d = $bindable({}), 'e-f': ef = $bindable() } = $props();
</script>

<p>{a}{b}{d}{ef}</p>
