<script>
	let obj = $state({ a: undefined });
</script>

<svelte:boundary onerror={(e) => console.log(e.name)}>
	<div bind:this={obj.a.el}></div>
</svelte:boundary>
