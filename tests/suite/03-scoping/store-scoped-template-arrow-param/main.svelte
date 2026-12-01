<script>
	import { writable } from 'svelte/store';
	const store = writable(0);
</script>

<button onclick={(store) => console.log($store)}>x</button>
