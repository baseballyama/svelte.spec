<svelte:options runes={false} />
<script>
	import C3_1 from './C3_1.svelte';
	import { build, probe } from './lib.js';
	export let label = undefined;
	probe('p', () => $$restProps);
	probe('b', () => $$restProps);
	probe('b', () => $$restProps);
</script>

<p data-own={1} {...$$restProps}></p>
<b {...$$restProps} {...$$restProps}></b>
<C3_1 {...$$restProps} />
