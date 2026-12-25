<script>
	import { hydratable } from 'svelte';
	await hydratable('k', () => new Promise((r) => setTimeout(() => r('v'), 5)));
</script>

<p>x</p>
