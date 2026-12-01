<script>
	let { value = $bindable(), other = $bindable() } = $props();
</script>

<button onclick={() => {
	value = 'child';
	other = 'child';
}}>{value} {other}</button>
