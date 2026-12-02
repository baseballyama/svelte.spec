<script>
	let { name } = $props();
	let count = $state(0);
</script>

<button onclick={() => count++}>{name} {count}</button>
<span>{name}</span>
