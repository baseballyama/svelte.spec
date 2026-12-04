<script>
	import { afterUpdate } from 'svelte';
	import { s0, s1 } from './stores.js';

	afterUpdate(() => {
		s1.set($s0 + 1);
	});
</script>
