<script>
	let { store, expose } = $props();
	let s = store;

	expose({
		read: () => $s,
		clear: () => {
			s = null;
		}
	});
</script>

<p>{$s}</p>
