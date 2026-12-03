<svelte:options runes />
<script>
	let x = $state(1);
</script>

<svelte:element this={"div"} a={x, 2}></svelte:element>
