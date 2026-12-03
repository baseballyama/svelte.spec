<script>
	let { store, expose } = $props();
	expose({
		read: () => $store,
		write: (v) => ($store = v)
	});
</script>

<p>{$store}</p>
