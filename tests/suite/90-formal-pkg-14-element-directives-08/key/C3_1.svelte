<svelte:options runes={false} />
<script>
	import { build, probe } from './lib.js';
	export let label = undefined;
	probe('b', () => $$restProps);
</script>

<b {...$$restProps}></b>
