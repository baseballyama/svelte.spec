<script>
	let { s = 1 } = $props();
</script>

<p>{#key s}<div></div>{/key}</p>
<form><b>{#key s}<i><form></form></i>{/key}</b></form>
