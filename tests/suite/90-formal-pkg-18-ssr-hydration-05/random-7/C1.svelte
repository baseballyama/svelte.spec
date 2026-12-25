<script>
	import { onMount } from 'svelte';
	import { script, ran, act, att } from './run.js';
	import { v } from './values.svelte.js';
	import C2 from './C2.svelte';
	const uid = $props.id();
	script('c1', uid);
	onMount(() => ran('onMount', 'e2'));
</script>

{#if v.g}<C2 />{#if v.f}<div id={v.a} {@attach att('u9')} use:act={'u10'}><span id={v.a}>{v.n}</span><button disabled={v.f} title={v.z}>{v.a}</button><p lang={v.z} data-n={v.n} role="x">{v.a}</p></div><div use:act={'u17'}><div title={v.z} {...v.o} {@attach att('u15')} {@attach att('u16')}><p {...v.o}>t11-{v.b}</p><img alt="" src={v.s} /><span {...v.o}>{v.n}</span><span lang={v.z} data-n={v.n} role="x" use:act={'u13'} use:act={'u14'}>t12-{v.b}</span></div><img alt="" src={v.s} /></div><input type="checkbox" checked={v.g} use:act={'u18'} />{/if}<div lang={v.z} data-n={v.n} role="x" use:act={'u22'}><input type="checkbox" checked={v.f} /><p id={v.a} use:act={'u20'} {@attach att('u21')}>t19-{v.a}</p></div><button disabled={v.f} title={v.z}>{v.a}</button>{/if}<img alt="" src={v.same} {@attach att('u23')} use:act={'u24'} /><span lang={v.z} data-n={v.n} role="x" use:act={'u26'} use:act={'u27'}>t25-{v.n}</span>
