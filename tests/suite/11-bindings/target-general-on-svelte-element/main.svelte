<script>
	let v = $state();
	let t = $state("text");
</script>

<svelte:element this={"div"} bind:clientWidth={v} bind:focused={v} />
