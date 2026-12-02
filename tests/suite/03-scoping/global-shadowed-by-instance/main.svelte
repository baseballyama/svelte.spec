<script>
	let x = $state(10);
	const Math = {
		min(a, b) {
			return 'potato';
		}
	};
</script>

<button onclick={() => (x = 3)}>{Math.min(x, 5)}</button>
<p>{globalThis.Math.min(x, 5)}</p>
