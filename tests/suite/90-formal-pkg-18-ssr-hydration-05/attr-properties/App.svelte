<script>
	import { script } from './run.js';
	import { v } from './values.svelte.js';
	script('root');
</script>

<div><input value={v.a} title={v.a} /><input value={v.n} title={v.a} /><input value={v.u} title={v.a} /></div><div><input type="checkbox" checked={v.f} /><input type="checkbox" checked={v.g} /></div><div><input type="checkbox" {...v.o} /><input type="checkbox" {...v.p} /></div><div><input {...v.q} title={v.a} /></div>
