<script>
	import { afterUpdate } from 'svelte';
	import { s2, s1 } from './stores.js';

	afterUpdate(() => {
		s1.set(Math.min($s2 + 1, 43));
	});
</script>
