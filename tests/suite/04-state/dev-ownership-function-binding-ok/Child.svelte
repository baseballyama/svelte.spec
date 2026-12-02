<script>
	let { arr = $bindable() } = $props();
</script>

<button onclick={() => arr.push(arr.length)}>{arr.length}</button>
