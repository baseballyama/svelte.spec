<script>
	let positive = $state(false);
</script>

<button onclick={() => (positive = !positive)}>toggle</button>
<p>{1 / (positive ? 0 : -0)}</p>
