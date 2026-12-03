<script>
	import { afterUpdate } from 'svelte';
	import { s1, s2 } from './stores.js';

	afterUpdate(() => {
		s2.set($s1 + 1);
	});
</script>
