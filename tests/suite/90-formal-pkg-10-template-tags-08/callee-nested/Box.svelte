<script>
	import { probe } from './lib.js';
	let { children } = $props();
</script>

<p {@attach probe('box')}>{@render children()}</p>
