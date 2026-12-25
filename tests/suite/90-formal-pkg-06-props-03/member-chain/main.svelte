<script>
	let { ...others } = $props();
</script>

<button onclick={() => console.log(others?.$$legacy.x)}>x</button>
