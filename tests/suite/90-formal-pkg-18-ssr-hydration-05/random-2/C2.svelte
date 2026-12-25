<script>
	import { onMount } from 'svelte';
	import { script, ran, act, att } from './run.js';
	import { v } from './values.svelte.js';
	import C3 from './C3.svelte';
	const uid = $props.id();
	script('c5', uid);
	onMount(() => ran('onMount', 'e6'));
	$effect(() => ran('effect', 'e7'));
</script>

<div {...v.o}><button disabled={v.f} title={v.z} {@attach att('u8')}>{v.a}</button><span title={v.z} {...v.o}>t9-{v.a}</span><input value={v.a} title={v.z} use:act={'u10'} use:act={'u11'} /><input value={v.a} title={v.z} {@attach att('u12')} /></div><span lang={v.z} data-n={v.n} role="x" use:act={'u13'}>{v.n}</span><C3 />
