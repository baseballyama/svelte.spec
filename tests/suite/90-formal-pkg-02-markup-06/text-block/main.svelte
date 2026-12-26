<script>
	let { s = 1 } = $props();
</script>

<table>{#if s}{#key s}x{/key}{/if}</table>
