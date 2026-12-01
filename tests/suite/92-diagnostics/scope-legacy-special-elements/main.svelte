<script>
	function f() {}
</script>

<svelte:component this={C} accesskey="x" onclick={f} />
<slot accesskey="x" role="bogus"></slot>
