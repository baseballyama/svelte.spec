<script>
	let v = $state();
	let t = $state("text");
</script>

<select bind:this={v} multiple={t}></select>
