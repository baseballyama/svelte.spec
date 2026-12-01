<script>
	let v = $state();
	let t = $state("text");
</script>

<select bind:value={v} multiple={t}></select>
