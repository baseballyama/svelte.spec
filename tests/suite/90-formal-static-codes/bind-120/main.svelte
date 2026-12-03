<script>
	let { x } = $props();
	let v = $state();
</script>

<select multiple bind:indeterminate={v}></select>
