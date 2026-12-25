<script>
	import { script } from './run.js';
	import { v } from './values.svelte.js';
	script('root');
</script>

<img alt="" src={v.a} title={v.x} /><img alt="" srcset={v.b} src={v.same} /><img alt="" {...v.o} /><div><link rel="x" href={v.a} /><a href={v.a}></a></div>
