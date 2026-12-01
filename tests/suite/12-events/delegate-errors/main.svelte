<script>
	function fail(code) {
		return () => {
			console.log(code);
			throw Object.assign(new Error(code), { code });
		};
	}
</script>

<div onclick={() => console.log('outer')}>
	<div onclick={fail('second_handler_error')}>
		<button onclick={fail('first_handler_error')}>x</button>
	</div>
</div>
