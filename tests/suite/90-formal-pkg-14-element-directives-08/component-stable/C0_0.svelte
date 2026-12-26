<svelte:options runes={true} />
<script>
	import C0_1 from './C0_1.svelte';
	import { build, probe } from './lib.js';
	let { label, ...rest } = $props();
	probe('p', () => rest);
</script>

<p {...rest}></p>
<C0_1 data-w={1} {...rest} />
