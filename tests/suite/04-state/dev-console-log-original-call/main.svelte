<script>
	const data = $state({ a: 1 });

	export function get() {
		return data;
	}
</script>

<button onclick={() => console.log('x', data)}>log</button>
