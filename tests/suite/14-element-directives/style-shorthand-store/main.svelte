<script>
	const color = {
		subscribe(fn) {
			console.log('subscribe');
			fn('red');
			return () => console.log('unsubscribe');
		}
	};
</script>

<p style:$color></p>
