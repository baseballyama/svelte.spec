<script>
	import { writable } from 'svelte/store';
	const count = writable(1);
</script>

<button onclick={() => count.update((n) => n + 1)}>inc</button>
<output>{$count}</output>
