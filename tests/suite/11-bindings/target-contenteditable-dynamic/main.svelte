<script>
	let v = $state();
	let t = $state("text");
</script>

<div contenteditable={t} bind:innerText={v}></div>
