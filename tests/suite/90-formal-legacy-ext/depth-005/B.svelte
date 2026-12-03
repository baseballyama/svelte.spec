<script>
	import { afterUpdate } from 'svelte';
	import { s2, s1 } from './stores.js';

	afterUpdate(() => {
		s1.set($s2 + 1);
	});
</script>
