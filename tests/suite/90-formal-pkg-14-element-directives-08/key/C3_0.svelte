<svelte:options runes={false} />
<script>
	import C3_1 from './C3_1.svelte';
	import { build, probe } from './lib.js';
	export let label = undefined;
	probe('p', () => $$restProps);
</script>

<p {...$$restProps}></p>
<C3_1 {...$$restProps} {...null} />
