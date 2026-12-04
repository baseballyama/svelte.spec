<script>
	import { afterUpdate } from 'svelte';
	import { s3, s0 } from './stores.js';

	afterUpdate(() => {
		s0.set(Math.min($s3 + 1, 4));
	});
</script>
