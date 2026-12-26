<svelte:options runes={true} />
<script>
	import C1_1 from './C1_1.svelte';
	import { build, probe } from './lib.js';
	let { label, ...rest } = $props();
	probe('p', () => rest);
</script>

<p {...rest}></p>
<C1_1 data-w={1} {...rest} />
