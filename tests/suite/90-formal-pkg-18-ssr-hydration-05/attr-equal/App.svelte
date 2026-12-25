<script>
	import { script } from './run.js';
	import { v } from './values.svelte.js';
	script('root');
</script>

<p id={v.a} {...v.o}>t-{v.a}</p><input value={v.a} /><img alt="" src={v.a} /><div>{@html v.h}</div>
