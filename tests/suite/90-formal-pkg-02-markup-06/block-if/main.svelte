<script>
	let { s = 1 } = $props();
</script>

<p>{#if s}<div></div>{/if}</p>
<form><b>{#if s}<i><form></form></i>{/if}</b></form>
