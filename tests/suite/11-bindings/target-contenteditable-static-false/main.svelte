<script>
	let v = $state();
	let t = $state("text");
</script>

<div contenteditable="false" bind:innerHTML={v}></div>
