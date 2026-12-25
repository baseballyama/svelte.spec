<script>
	let x = 0, y;
	import { count as effects } from './stores.js';
	const f = () => $effects;
	$: y = x;
</script>

{$effects}
