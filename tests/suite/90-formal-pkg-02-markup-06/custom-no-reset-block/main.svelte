<script>
	let { s = 1 } = $props();
</script>

<form><x-a>{#if s}<form></form>{/if}</x-a></form>
