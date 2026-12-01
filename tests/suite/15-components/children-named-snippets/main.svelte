<script>
	import Card from './Card.svelte';
</script>

<Card>
	{#snippet header(text)}<i>{text}</i>{/snippet}
	body
	{#snippet footer()}end{/snippet}
	<span>{#snippet nested()}{/snippet}</span>
</Card>
