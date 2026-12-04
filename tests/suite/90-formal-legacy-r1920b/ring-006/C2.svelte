<script>
	import { afterUpdate } from 'svelte';
	import { s2, s0 } from './stores.js';

	afterUpdate(() => {
		s0.set(Math.min($s2 + 1, 17));
	});
</script>
