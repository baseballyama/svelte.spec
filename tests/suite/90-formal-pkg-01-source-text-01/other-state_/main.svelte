<script>
	let x = 0, y;
	import { count as state_ } from './stores.js';
	const f = () => $state_;
	$: y = x;
</script>

{$state_}
