<svelte:options runes={false} />

<script>
	import Child from './Child.svelte';
	import { list, increment } from './state.svelte.js';
</script>

<Child {list} item={list[0]} let:item><p>{item.v}</p></Child>
<button on:click={increment}>x</button>
