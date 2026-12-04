<script>
	import { afterUpdate } from 'svelte';
	import { s3, s4 } from './stores.js';

	afterUpdate(() => {
		s4.set(Math.min($s3 + 1, 9));
	});
</script>
