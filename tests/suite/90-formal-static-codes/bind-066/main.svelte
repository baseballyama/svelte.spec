<script>
	let { x } = $props();
	let v = $state();
</script>

<select multiple bind:group={v}></select>
