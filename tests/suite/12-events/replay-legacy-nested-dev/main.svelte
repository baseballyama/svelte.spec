<script>
	import Child from './Child.svelte';
	import { emulate_browser } from './emulate.js';
	emulate_browser([['img', 'load'], ['link', 'load']]);
	const items = ['a', 'b'];
</script>

{#each items as item}
	{#if item}
		<img alt={item} onload={() => console.log('img loaded', item)} />
	{/if}
{/each}
<Child name="child" />
