<svelte:options customRenderer="./renderer2.js" />
<script>
	import Child from './Child.svelte';
	import { guest } from './renderer2.js';
	let items = $state.raw(['a', 'b', 'c']);
	export function reverse() { items = items.toReversed(); }
	$effect(() => { console.log(items.join(''), guest.textContent); });
</script>
{#each items as item (item)}<Child {item} />{/each}
