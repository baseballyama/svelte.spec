<script>
	let { a, b = 1, c: d, e: f = 2, 'g-h': gh, 3: three, ...rest } = $props();
</script>

<p>{a}{b}{d}{f}{gh}{three}{rest.x}</p>
