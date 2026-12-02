<script>
	import Nested from './Nested.svelte';
	const tags = [{ t: 'div', content: 'hello' }, { t: 'input' }];
</script>

<svelte:element this={'br'}><Nested /></svelte:element>
{#each tags as tag}
	<svelte:element this={tag.t}>{#if tag.t !== 'input'}{tag.content}{/if}</svelte:element>
{/each}
