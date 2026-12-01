<script>
	import { hydratable } from 'svelte';
	hydratable('f', () => () => 1);
</script>

<p>child</p>
