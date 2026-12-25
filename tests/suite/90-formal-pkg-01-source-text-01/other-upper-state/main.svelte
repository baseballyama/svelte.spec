<script>
	let x = 0, y;
	import { count as State } from './stores.js';
	const f = () => $State;
	$: y = x;
</script>

{$State}
