<svelte:options runes={true} />
<script>
	import C0_1 from './C0_1.svelte';
	import { build, probe } from './lib.js';
	let props = $props();
	probe('p', () => props);
</script>

<p {...props}></p>
<C0_1 {...props} />
