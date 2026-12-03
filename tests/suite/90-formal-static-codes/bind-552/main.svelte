<script>
	let { x } = $props();
	let v = $state();
</script>

<select multiple bind:activeElement={v}></select>
