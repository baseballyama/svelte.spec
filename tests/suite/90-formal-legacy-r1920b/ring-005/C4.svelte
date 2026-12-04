<script>
	import { afterUpdate } from 'svelte';
	import { s4, s0 } from './stores.js';

	afterUpdate(() => {
		s0.set($s4 + 1);
	});
</script>
