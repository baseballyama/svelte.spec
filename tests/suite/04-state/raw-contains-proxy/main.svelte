<script>
	let first = $state({ done: false });
	let items = $state.raw([first]);
</script>

<button onclick={() => (items[0].done = !items[0].done)}>{items[0].done}</button>
