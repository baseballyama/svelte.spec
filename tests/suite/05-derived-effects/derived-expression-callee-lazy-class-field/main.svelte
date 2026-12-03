<script>
	let count = $state(0);
	let get = () => 'first ' + count;

	class Box {
		label = $derived(get());
	}

	const box = new Box();
	get = () => 'second ' + count;
</script>

<button onclick={() => count++}>{box.label}</button>
