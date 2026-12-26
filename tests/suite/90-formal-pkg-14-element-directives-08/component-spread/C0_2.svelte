<svelte:options runes={true} />
<script>
	import { build, probe } from './lib.js';
	let props = $props();
	probe('i', () => props);
</script>

<i {...props}></i>
