<svelte:options runes={true} />
<script>
	import C2_1 from './C2_1.svelte';
	import { build, probe } from './lib.js';
	let { label, ...rest } = $props();
	probe('p', () => rest);
</script>

<p {...rest}></p>
<C2_1 {...rest} {...null} />
