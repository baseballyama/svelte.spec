<script>
	let v = $state();
</script>

<div {...{ contenteditable: 'true' }} bind:textContent={v}></div>
