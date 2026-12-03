<script>
	import { store } from './state.js';
	import Child from './Child.svelte';
	store.set({ value: 0 });
</script>

<Child value={$store.value} />
<span>{$store.value}</span>
<button on:click={() => store.set({ value: 1 })}>1</button>
