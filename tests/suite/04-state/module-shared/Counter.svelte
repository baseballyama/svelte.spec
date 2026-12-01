<script>
	import { counter, increment } from './shared.svelte.js';
</script>

<button onclick={increment}>{counter.count}</button>
