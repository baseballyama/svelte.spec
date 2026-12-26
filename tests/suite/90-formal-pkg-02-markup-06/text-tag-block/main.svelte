<script>
	let { s = 1 } = $props();
</script>

<tbody>{#each [s] as v}{v}{/each}</tbody>
