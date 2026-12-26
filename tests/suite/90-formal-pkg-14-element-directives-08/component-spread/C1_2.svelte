<svelte:options runes={true} />
<script>
	import { build, probe } from './lib.js';
	let { label, ...rest } = $props();
	probe('i', () => rest);
</script>

<i {...rest}></i>
