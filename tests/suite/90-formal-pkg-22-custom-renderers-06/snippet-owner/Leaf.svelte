<script>
	import { enter } from './record.js';
	let { s, c } = $props();
	enter("component Leaf");
</script>
{@render s?.()}<i>{@render c?.()}</i>
