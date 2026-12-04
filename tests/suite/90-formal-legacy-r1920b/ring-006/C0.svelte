<script>
	import { afterUpdate } from 'svelte';
	import { s0, s1 } from './stores.js';

	afterUpdate(() => {
		s1.set(Math.min($s0 + 1, 17));
	});
</script>
