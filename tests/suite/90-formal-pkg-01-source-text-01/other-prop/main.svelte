<script>
	let x = 0, y;
	import { count as prop } from './stores.js';
	const f = () => $prop;
	$: y = x;
</script>

{$prop}
