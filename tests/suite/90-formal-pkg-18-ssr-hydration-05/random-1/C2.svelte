<script>
	import { script, act, att } from './run.js';
	import { v } from './values.svelte.js';
	script('c10');
</script>

<input value={v.a} title={v.z} {@attach att('u11')} /><span>t12-{v.a}</span><span title={v.z} {...v.o} {@attach att('u14')}>t13-{v.b}</span><span lang={v.z} data-n={v.n} role="x" use:act={'u16'} {@attach att('u17')}>t15-{v.b}</span>
