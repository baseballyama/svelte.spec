<script>
	import { useLogger } from './logger.svelte.js';
	let n = $state(0);
	useLogger(() => n);
</script>

<button onclick={() => n++}>inc</button>
