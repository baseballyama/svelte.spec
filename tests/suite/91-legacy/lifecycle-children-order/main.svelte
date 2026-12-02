<script>
	import { afterUpdate, beforeUpdate, onMount } from 'svelte';
	import Item from './Item.svelte';
	let n = 0;
	function logRender(n) {
		console.log('parent: render ' + n);
		return 'parent';
	}
	beforeUpdate(() => console.log('parent: beforeUpdate ' + n));
	afterUpdate(() => console.log('parent: afterUpdate ' + n));
	onMount(() => console.log('parent: onMount ' + n));
</script>

{n}
<ul>
	{#each [1, 2] as index}
		<Item {index} {n} />
	{/each}
</ul>
<button on:click={() => (n += 1)}>inc</button>
