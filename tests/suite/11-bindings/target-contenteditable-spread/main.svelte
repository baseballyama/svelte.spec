<script>
	let v = $state();
	let t = $state("text");
</script>

<div {...{ contenteditable: true }} bind:textContent={v}></div>
