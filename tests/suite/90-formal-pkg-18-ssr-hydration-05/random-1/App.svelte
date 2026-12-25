<script>
	import { script, ran, act, att } from './run.js';
	import { v } from './values.svelte.js';
	import C1 from './C1.svelte';
	import C2 from './C2.svelte';
	const uid = $props.id();
	script('root', uid);
	$effect(() => ran('effect', 'e1'));
</script>

<div>{@html v.h}</div>{#if v.yes}{#if v.f}<button disabled={v.g} title={v.z} {@attach att('u2')} {@attach att('u3')}>{v.n}</button><C1 />{/if}<p lang={v.z} data-n={v.n} role="x" use:act={'u9'}>t8-{v.n}</p>{#if v.f}<C2 /><span {...v.o}>{v.n}</span>{:else}<img alt="" src={v.s} /><div lang={v.z} data-n={v.n} role="x" {@attach att('u38')}><div {...v.o} {@attach att('u33')}><div {...v.o} {@attach att('u23')} use:act={'u24'}><span {@attach att('u19')} {@attach att('u20')}>t18-{v.b}</span><p use:act={'u21'} {@attach att('u22')}>{v.b}</p></div><img alt="" src={v.s} /><input value={v.b} title={v.z} use:act={'u25'} use:act={'u26'} /><div id={v.a}><img alt="" src={v.s} /><span {...v.o}>{v.n}</span><div lang={v.z} data-n={v.n} role="x" {@attach att('u30')}><img alt="" src={v.same} use:act={'u27'} /><button disabled={v.f} title={v.z}>t28-{v.n}</button><p>t29-{v.n}</p></div><input value={v.n} title={v.z} use:act={'u31'} use:act={'u32'} /></div></div><div lang={v.z} data-n={v.n} role="x" {@attach att('u37')}><img alt="" src={v.s} {@attach att('u34')} {@attach att('u35')} /><button disabled={v.g} title={v.z}>t36-{v.b}</button></div><input value={v.a} title={v.z} /></div>{/if}<img alt="" src={v.same} use:act={'u39'} {@attach att('u40')} />{/if}<button disabled={v.f} title={v.z} {@attach att('u42')} {@attach att('u43')}>t41-{v.a}</button>
