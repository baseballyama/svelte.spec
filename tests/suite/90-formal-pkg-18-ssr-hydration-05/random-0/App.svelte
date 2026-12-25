<script>
	import { script, act, att } from './run.js';
	import { v } from './values.svelte.js';
	import C1 from './C1.svelte';
	const uid = $props.id();
	script('root', uid);
</script>

{#if v.f}{#if v.g}{#if v.yes}<img alt="" src={v.same} /><p {...v.o}>{v.a}</p><p lang={v.z} data-n={v.n} role="x" use:act={'u1'} {@attach att('u2')}>{v.a}</p><img alt="" src={v.s} use:act={'u3'} {@attach att('u4')} />{:else}<span id={v.a} use:act={'u6'} use:act={'u7'}>t5-{v.a}</span><img alt="" src={v.same} use:act={'u8'} /><img alt="" src={v.same} />{/if}<C1 /><input type="checkbox" checked={v.f} />{/if}<div use:act={'u16'} use:act={'u17'}><span lang={v.z} data-n={v.n} role="x" {@attach att('u14')}>t13-{v.a}</span><span>t15-{v.b}</span></div>{:else}<p id={v.a}>t18-{v.b}</p><input value={v.n} title={v.z} use:act={'u19'} {@attach att('u20')} /><div title={v.z} {...v.o} use:act={'u26'}><span title={v.z} {...v.o} {@attach att('u22')}>t21-{v.n}</span><span id={v.a} {@attach att('u24')} use:act={'u25'}>t23-{v.b}</span></div>{/if}<button disabled={v.f} title={v.z}>t27-{v.n}</button><input value={v.n} title={v.z} /><button disabled={v.f} title={v.z} {@attach att('u28')} use:act={'u29'}>{v.n}</button>
