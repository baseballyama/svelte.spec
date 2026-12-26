<script>
	let { s = 1 } = $props();
</script>

<form>{#if s}<div><form></form></div>{/if}</form>
