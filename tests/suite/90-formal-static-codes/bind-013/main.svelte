<script>
	let { x } = $props();
	let v = $state();
</script>

<select multiple={x} bind:value={v}></select>
