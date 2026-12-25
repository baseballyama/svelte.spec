<script>
	import { onMount } from 'svelte';
	import { script, ran, act } from './run.js';
	import { v } from './values.svelte.js';
	import C3 from './C3.svelte';
	script('c6');
	onMount(() => ran('onMount', 'e7'));
</script>

<button disabled={v.g} title={v.z} use:act={'u9'} use:act={'u10'}>t8-{v.n}</button><C3 />
