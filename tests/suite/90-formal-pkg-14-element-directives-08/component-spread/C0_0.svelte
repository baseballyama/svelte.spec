<svelte:options runes={true} />
<script>
	import C0_1 from './C0_1.svelte';
	import { build, probe } from './lib.js';
	let props = $props();
	probe('p', () => props);
	probe('b', () => props);
	probe('b', () => props);
</script>

<p data-own={1} {...props}></p>
<b {...props} {...props}></b>
<C0_1 {...props} />
