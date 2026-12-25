<script>
	import { onMount } from 'svelte';
	import { script, ran, act, att } from './run.js';
	import { v } from './values.svelte.js';
	import C3 from './C3.svelte';
	script('c3');
	onMount(() => ran('onMount', 'e4'));
	$effect(() => ran('effect', 'e5'));
</script>

<span use:act={'u6'} {@attach att('u7')}>{v.b}</span>{#if v.g}<img alt="" src={v.same} /><img alt="" src={v.s} /><button disabled={v.f} title={v.z} {@attach att('u9')}>t8-{v.b}</button>{/if}<C3 /><p>t19-{v.a}</p>
