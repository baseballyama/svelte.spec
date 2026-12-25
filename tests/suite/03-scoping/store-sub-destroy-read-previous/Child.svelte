<script>
	import { get } from 'svelte/store';

	let { store } = $props();

	$effect(() => () => console.log($store, get(store)));
</script>

<p>{$store}</p>
