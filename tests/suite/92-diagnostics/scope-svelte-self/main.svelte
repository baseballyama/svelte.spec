<script>
	export let x;
	function f() {}
</script>

{#if x}
	<svelte:self accesskey="x" role="bogus" scope="col" onclick={f} />
{/if}
