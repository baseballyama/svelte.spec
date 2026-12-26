<script>
	let { s = 1 } = $props();
</script>

<p>{#await s then v}<div></div>{/await}</p>
<form><b>{#await s then v}<i><form></form></i>{/await}</b></form>
