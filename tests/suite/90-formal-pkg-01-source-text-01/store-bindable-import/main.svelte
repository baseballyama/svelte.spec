<script>
	let x = 0, y;
	import { bindable } from './stores.js';
	$: y = x;
</script>

{$bindable}
