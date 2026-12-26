<svelte:options runes={false} />
<script>
	import { build, probe } from './lib.js';
	export let label = undefined;
	probe('i', () => $$restProps);
</script>

<i {...$$restProps}></i>
