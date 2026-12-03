<script>
	async function f() {
		for await (const x of []) {}
	}
</script>

<p>{typeof f}</p>
