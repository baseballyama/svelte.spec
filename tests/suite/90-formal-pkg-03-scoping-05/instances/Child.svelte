<script>
	import { say } from './stores.js';
	let { store } = $props();
	const s = store;
</script>

{say(() => $s)}
