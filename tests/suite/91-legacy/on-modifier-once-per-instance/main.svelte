<script>
	import Button from './Button.svelte';
</script>

<Button />
<Button />
{#each ['a', 'b'] as item}
	<span on:click|once={() => console.log(item)}>{item}</span>
{/each}
