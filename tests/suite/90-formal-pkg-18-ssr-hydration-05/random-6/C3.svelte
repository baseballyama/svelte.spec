<script>
	import { script } from './run.js';
	import { v } from './values.svelte.js';
	const uid = $props.id();
	script('c11', uid);
</script>

<img alt="" src={v.same} /><span {...v.o}>t12-{v.n}</span>
