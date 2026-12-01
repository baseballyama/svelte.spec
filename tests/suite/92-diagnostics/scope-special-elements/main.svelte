<script>
	function f() {}
</script>

<svelte:window onmouseover={f} />
<svelte:document onclick={f} />
<svelte:body onclick={f} onmouseout={f} />
<svelte:head><title>t</title></svelte:head>
