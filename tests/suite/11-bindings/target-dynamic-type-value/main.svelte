<script>
	let v = $state();
	let t = $state("text");
</script>

<input type={t} bind:value={v} />
