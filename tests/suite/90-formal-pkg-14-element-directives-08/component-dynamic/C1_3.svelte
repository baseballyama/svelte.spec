<svelte:options runes={false} />
<script>
	import { build, probe } from './lib.js';
	probe('i', () => $$props);
</script>

<i {...$$props}></i>
