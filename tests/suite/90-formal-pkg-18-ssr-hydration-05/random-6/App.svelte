<script>
	import { onMount } from 'svelte';
	import { script, ran, act, att } from './run.js';
	import { v } from './values.svelte.js';
	import C1 from './C1.svelte';
	import C4 from './C4.svelte';
	const uid = $props.id();
	script('root', uid);
	$effect(() => ran('effect', 'e1'));
	onMount(() => ran('onMount', 'e2'));
</script>

<C1 />{#if v.g}<C4 /><div lang={v.z} data-n={v.n} role="x" {@attach att('u42')} use:act={'u43'}><div><img alt="" src={v.s} use:act={'u20'} {@attach att('u21')} /><img alt="" src={v.s} use:act={'u22'} /><img alt="" src={v.s} {@attach att('u23')} {@attach att('u24')} /><button disabled={v.g} title={v.z} use:act={'u26'}>t25-{v.n}</button></div><div id={v.a} use:act={'u39'}><button disabled={v.g} title={v.z} use:act={'u28'} use:act={'u29'}>t27-{v.a}</button><div id={v.a} use:act={'u36'}><span id={v.a}>{v.n}</span><img alt="" src={v.s} {@attach att('u30')} use:act={'u31'} /><div id={v.a} {@attach att('u35')}><img alt="" src={v.s} /><input type="checkbox" checked={v.g} /><p {...v.o} {@attach att('u33')}>t32-{v.n}</p><img alt="" src={v.same} use:act={'u34'} /></div><button disabled={v.f} title={v.z}>{v.a}</button></div><button disabled={v.f} title={v.z}>{v.n}</button><img alt="" src={v.s} use:act={'u37'} {@attach att('u38')} /></div><span {...v.o}>t40-{v.n}</span><img alt="" src={v.s} use:act={'u41'} /></div>{:else}<div id={v.a}><input type="checkbox" checked={v.g} /><span>{v.n}</span><img alt="" src={v.s} use:act={'u44'} use:act={'u45'} /></div><span use:act={'u47'}>t46-{v.a}</span><input type="checkbox" checked={v.f} />{/if}<div lang={v.z} data-n={v.n} role="x" {@attach att('u49')}><input value={v.n} title={v.z} /><img alt="" src={v.same} {@attach att('u48')} /></div><p id={v.a} {@attach att('u50')}>{v.a}</p>
