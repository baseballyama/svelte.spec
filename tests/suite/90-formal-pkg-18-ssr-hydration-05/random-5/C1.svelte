<script>
	import { onMount } from 'svelte';
	import { script, ran, act, att } from './run.js';
	import { v } from './values.svelte.js';
	import C2 from './C2.svelte';
	const uid = $props.id();
	script('c2', uid);
	onMount(() => ran('onMount', 'e3'));
	$effect(() => ran('effect', 'e4'));
</script>

<C2 /><p id={v.a}>{v.a}</p><div><img alt="" src={v.same} /><button disabled={v.f} title={v.z}>{v.n}</button></div><p title={v.z} {...v.o} use:act={'u24'} {@attach att('u25')}>{v.a}</p>
