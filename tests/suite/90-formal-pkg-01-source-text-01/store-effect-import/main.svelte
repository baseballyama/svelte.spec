<script>
	let x = 0, y;
	import { effect } from './stores.js';
	$: y = x;
</script>

{$effect}
