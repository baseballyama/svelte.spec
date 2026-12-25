<script>
	import { hydratable } from 'svelte';
	const v = hydratable('k', () => 'inner value');
</script>

<b>{v}</b>
