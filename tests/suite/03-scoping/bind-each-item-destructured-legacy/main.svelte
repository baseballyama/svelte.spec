<script>
	let items = [{ text: 'a' }];
</script>

{#each items as { text }}
	<input bind:value={text} />
{/each}
<p>{items[0].text}</p>
