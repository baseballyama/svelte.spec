<script>
	const object = $state({ items: null });

	function add() {
		(object.items ??= []).push(1);
	}
</script>

<button onclick={add}>{JSON.stringify(object.items)}</button>
