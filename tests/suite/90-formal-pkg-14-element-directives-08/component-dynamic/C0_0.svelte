<svelte:options runes={true} />
<script>
	import { build, probe } from './lib.js';
	let props = $props();
	probe('p', () => props);
</script>

<p {...props}></p>
