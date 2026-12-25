<script>
	import { script } from './run.js';
	import { v } from './values.svelte.js';
	import C1 from './C1.svelte';
	script('root');
</script>

<div title={v.t}>{@html v.a}</div>{@html v.a}<p>{v.t}</p><div>{@html v.e}<i></i></div><C1 />
