<script>
	let count = $state(0);
	let doubled = $derived(count * 2);
	let tripled = $state(count * 3);
</script>

<button onclick={() => count++}>{doubled} {tripled}</button>
