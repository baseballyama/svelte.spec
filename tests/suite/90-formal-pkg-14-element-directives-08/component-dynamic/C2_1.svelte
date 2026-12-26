<svelte:options runes={true} />
<script>
	import { build, probe } from './lib.js';
	let { label, ...rest } = $props();
	probe('b', () => rest);
	probe('u', () => rest);
</script>

<b {...rest}></b>
<u {...rest}></u>
