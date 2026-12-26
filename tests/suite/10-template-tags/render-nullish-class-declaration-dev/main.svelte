<svelte:options runes />

<script>
	class A {}
	A = null;
</script>

<svelte:boundary onerror={(e) => console.log(e instanceof Error)}>
	<div>{@render A()}</div>
</svelte:boundary>
