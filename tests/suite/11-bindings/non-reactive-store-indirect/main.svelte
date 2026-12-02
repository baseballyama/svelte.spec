<script>
	import { writable } from 'svelte/store';
	import Child from './Child.svelte';
	const array = writable([{ name: 'a' }]);
	const single = writable({ name: 'b' });
</script>

{#each $array as item}
	<input class="each" bind:value={item.name} />
{/each}
<Child bind:obj={$single} />
<output>{$array[0].name} {$single.name}</output>
