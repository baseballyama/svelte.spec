<script>
	import { writable } from 'svelte/store';
	import Child from './Child.svelte';
	const plain = [{ name: 'a' }];
	const single = writable({ name: 'b' });
</script>

{#each plain as item}
	<input class="each" bind:value={item.name} />
{/each}
<Child obj={$single} />
