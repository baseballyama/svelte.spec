<script>
	let x = 0, y;
	import { count as _ } from './stores.js';
	const f = () => $_;
	$: y = x;
</script>

{$_}
