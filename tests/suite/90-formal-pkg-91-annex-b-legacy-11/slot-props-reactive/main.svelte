<script>
	import Child from './Child.svelte';
	import Leaf from './Leaf.svelte';
	import Counter from './Counter.svelte';
</script>

<Child let:v let:l>{v}{#if v > 1}<b>{v}</b>{/if}{#each l as x}<i>{x}{v}</i>{/each}<p title={v}>p</p><Counter label={v} /><Leaf let:w><u>{v}{w}</u></Leaf></Child>
