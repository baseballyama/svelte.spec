<script>
	import { onMount } from 'svelte';
	import { script, ran, act, att } from './run.js';
	import { v } from './values.svelte.js';
	script('c4');
	onMount(() => ran('onMount', 'e5'));
</script>

<button disabled={v.g} title={v.z} {@attach att('u6')} use:act={'u7'}>{v.a}</button><span title={v.z} {...v.o}>{v.a}</span><input type="checkbox" checked={v.f} />
