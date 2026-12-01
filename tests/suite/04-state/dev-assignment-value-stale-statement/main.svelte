<script>
	const object = $state({ items: null, other: null });

	function reset() {
		object.items = [];
	}
</script>

<button onclick={reset}>reset</button>
<button onclick={() => (object.other = { a: 1 })}>other</button>
<p>{JSON.stringify(object)}</p>
