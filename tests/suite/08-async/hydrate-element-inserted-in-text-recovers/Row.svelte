<script>
	let { item } = $props();
</script>

<li>{#if item.first}<b>first</b>{:else}{item.title}{/if} {#if item.important}<i>!</i>{/if}</li>
