<script>
	let n = $state(1);
	let { value = n * 10 } = $props();
</script>

<button onclick={() => n++}>{value}</button>
