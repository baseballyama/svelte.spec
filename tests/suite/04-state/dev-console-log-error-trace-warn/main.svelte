<script>
	const data = $state({ a: 1 });
</script>

<button onclick={() => {
	console.error(data);
	console.trace(data);
	console.warn('x', data);
}}>log</button>
