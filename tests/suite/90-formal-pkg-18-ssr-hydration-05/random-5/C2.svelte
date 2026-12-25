<script>
	import { script, act, att } from './run.js';
	import { v } from './values.svelte.js';
	const uid = $props.id();
	script('c5', uid);
</script>

{#if v.yes}<span {...v.o} use:act={'u6'}>{v.a}</span><div {...v.o} {@attach att('u11')} use:act={'u12'}><p id={v.a} {@attach att('u8')} {@attach att('u9')}>t7-{v.b}</p><input type="checkbox" checked={v.g} /><span>t10-{v.n}</span></div><p lang={v.z} data-n={v.n} role="x">t13-{v.n}</p>{:else}<input value={v.b} title={v.z} /><div lang={v.z} data-n={v.n} role="x" use:act={'u20'} use:act={'u21'}><button disabled={v.g} title={v.z} use:act={'u14'}>{v.a}</button><span {@attach att('u15')} use:act={'u16'}>{v.b}</span><p {@attach att('u18')} {@attach att('u19')}>t17-{v.b}</p></div><span {...v.o}>{v.a}</span>{/if}<img alt="" src={v.s} use:act={'u22'} /><button disabled={v.g} title={v.z}>t23-{v.n}</button>
