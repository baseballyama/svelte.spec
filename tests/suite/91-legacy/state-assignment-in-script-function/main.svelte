<script>
	let items = [];
	function add() {
		for (let i = 0; i < 2; i += 1) {
			items = [...items, items.length];
		}
	}
</script>

<button on:click={add}>add</button>
<p>{items.join(',')}</p>
