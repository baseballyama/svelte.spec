<script>
	import { afterUpdate } from 'svelte';
	import { s2, s0 } from './stores.js';

	afterUpdate(() => {
		s0.set($s2 + 1);
	});
</script>
