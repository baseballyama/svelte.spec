<script>
	let x = 0, y;
	import { props } from './stores.js';
	$: y = x;
</script>

{$props}
