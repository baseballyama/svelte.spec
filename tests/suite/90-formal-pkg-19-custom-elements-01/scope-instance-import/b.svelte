<svelte:options
	customElement={{
		tag: 'ce-f-p1901-scope-instance-import-b',
		shadow: { mode: MODE },
		extend: m2
	}}
/>

<script module>
	import { MODE } from './lib.js';
</script>

<script>
	import { mixin as m2 } from './lib.js';
	let { p } = $props();
	const show = (v) => typeof v + ':' + String(v);
</script>

<p>{['p=' + show(p)].join('|')}</p>
