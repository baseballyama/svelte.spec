<script>
	import { script } from './run.js';
	import { v } from './values.svelte.js';
	import C1 from './C1.svelte';
	const uid = $props.id();
	script('root', uid);
</script>

<C1 /><p id={v.a}>{v.n}</p><input value={v.n} title={v.z} /><input type="checkbox" checked={v.f} />
