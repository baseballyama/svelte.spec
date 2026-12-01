<script>
	const store = {
		subscribe(fn) {
			fn('...');
			fn('Hello');
			return () => {};
		}
	};
	const hello = $derived($store);
</script>

<p>{hello}</p>
