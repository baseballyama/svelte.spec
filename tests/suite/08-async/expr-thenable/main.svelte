<script>
	let n = $state(1);

	function thenable(value) {
		return {
			then(resolve) {
				setTimeout(() => resolve(value), 0);
			}
		};
	}
</script>

<button onclick={() => n++}>more</button>
<output>{await thenable(n * 10)}</output>
