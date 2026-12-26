<svelte:options runes={false} />
<script>
	import C2_2 from './C2_2.svelte';
	import { build, probe } from './lib.js';
</script>

<C2_2 {...$$props} {@attach build({fn: 'z'})} />
