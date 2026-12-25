<script>
	let x = 0, y;
	import * as stores from './stores.js';
	const { state } = stores;
	$: y = x;
</script>

{$state}
