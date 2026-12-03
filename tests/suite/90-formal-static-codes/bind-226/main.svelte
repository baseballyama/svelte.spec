<script>
	let { x } = $props();
	let v = $state();
</script>

<input type="{x}" bind:textContent={v}>
