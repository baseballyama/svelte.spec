<script>
	let { a, ...rest } = $props();
</script>

<p>{Object.keys(rest).join(',')} {rest.b} {Object.getPrototypeOf(rest) === Object.prototype}</p>
