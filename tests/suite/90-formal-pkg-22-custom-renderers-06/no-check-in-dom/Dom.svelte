<script>
	import { enter } from './record.js';
	let { s, f } = $props();
	enter("component Dom");
</script>
<p>{@render s?.()}</p>{@render f?.()}
