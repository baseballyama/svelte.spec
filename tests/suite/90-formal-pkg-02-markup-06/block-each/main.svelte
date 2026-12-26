<script>
	let { s = 1 } = $props();
</script>

<p>{#each [s] as v}<div></div>{/each}</p>
<form><b>{#each [s] as v}<i><form></form></i>{/each}</b></form>
