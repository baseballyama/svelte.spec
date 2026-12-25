<script>
	import { say } from './stores.js';
	let { stores } = $props();
	const [a, b, c] = stores;
</script>

{say(() => $a)}{say(() => $b)}{say(() => $c)}
