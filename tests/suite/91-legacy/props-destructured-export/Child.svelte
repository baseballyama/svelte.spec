<script>
	export let { a, b: [c] } = { a: 1, b: [2] };
</script>

<p>{a} {c}</p>
