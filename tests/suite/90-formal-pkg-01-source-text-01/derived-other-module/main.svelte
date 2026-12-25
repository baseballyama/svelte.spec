<script>
	let x = 0, y;
	import { derived } from './stores.js';
	$: y = x;
</script>

{$derived}
