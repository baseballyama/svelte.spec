<script>
	import { afterUpdate } from 'svelte';
	import { s2, s3 } from './stores.js';

	afterUpdate(() => {
		s3.set(Math.min($s2 + 1, 9));
	});
</script>
