<script>
	import { hydratable } from 'svelte';

	hydratable('late', () => new Promise((f) => setTimeout(() => f(1), 10)));
	throw new Error('user');
</script>
