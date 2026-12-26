<script>
	let { s = 1 } = $props();
</script>

<p>{#if s}x{:else}<div></div>{/if}</p>
<form><b>{#if s}x{:else}<i><form></form></i>{/if}</b></form>
