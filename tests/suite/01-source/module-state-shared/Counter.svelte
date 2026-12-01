<script>
	import { shared } from './store.svelte.js';
</script>

<button onclick={() => shared.count++}>{shared.count}</button>
