<script>
	const handle = {
		unsubscribe() {
			console.log('unsubscribe', this === handle);
		}
	};
	const observable = {
		subscribe(fn) {
			fn('rx');
			return handle;
		}
	};
</script>

<p>{$observable}</p>
