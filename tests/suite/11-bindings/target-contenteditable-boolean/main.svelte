<script>
	let v = $state();
	let t = $state("text");
</script>

<div contenteditable bind:textContent={v}></div>
