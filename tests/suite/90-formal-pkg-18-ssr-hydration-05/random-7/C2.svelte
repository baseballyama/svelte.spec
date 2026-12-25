<script>
	import { script, act, att } from './run.js';
	import { v } from './values.svelte.js';
	const uid = $props.id();
	script('c3', uid);
</script>

<input type="checkbox" checked={v.f} {@attach att('u4')} {@attach att('u5')} /><p lang={v.z} data-n={v.n} role="x" use:act={'u7'} use:act={'u8'}>t6-{v.n}</p>
