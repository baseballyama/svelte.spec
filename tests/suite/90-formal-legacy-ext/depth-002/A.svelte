<script>
	import { afterUpdate } from 'svelte';
	import { s1, s2 } from './stores.js';

	afterUpdate(() => {
		s2.set(Math.min($s1 + 1, 29));
	});
</script>
