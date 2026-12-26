<svelte:options runes={false} />
<script>
	import C3_2 from './C3_2.svelte';
	import { build, probe } from './lib.js';
	export let label = undefined;
</script>

<C3_2 {...$$restProps} {@attach build({fn: 'z'})} />
