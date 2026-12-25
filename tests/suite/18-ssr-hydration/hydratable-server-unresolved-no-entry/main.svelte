<script>
	import { hydratable } from 'svelte';
	try {
		hydratable('k', () => [new Promise((r) => setTimeout(() => r('v'), 5)), () => {}]);
	} catch {
		console.log('threw');
	}
</script>

<p>x</p>
