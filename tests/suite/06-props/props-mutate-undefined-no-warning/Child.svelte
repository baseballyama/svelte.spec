<script>
	let { value = $bindable({ n: 1 }) } = $props();
</script>

<button onclick={() => value.n++}>{value.n}</button>
