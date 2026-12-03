<script>
	const value = {
		toString() {
			console.log('toString');
			return 'red';
		}
	};
	const color = {
		subscribe(fn) {
			console.log('subscribe');
			fn(value);
			return () => console.log('unsubscribe');
		}
	};
</script>

<p style:$color></p>
