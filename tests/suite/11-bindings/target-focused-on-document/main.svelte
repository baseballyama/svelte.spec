<script>
	let a = $state(false);
	let b = $state(false);
	let c = $state();
	let d = $state();
</script>

<svelte:document bind:focused={a} bind:this={c} />
<svelte:window bind:focused={b} bind:this={d} />
