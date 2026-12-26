<svelte:options runes={true} />
<script>
	import C1_1 from './C1_1.svelte';
	import { build, probe } from './lib.js';
	let props = $props();
	probe('p', () => props);
</script>

<p {...props}></p>
<C1_1 {...props} />
