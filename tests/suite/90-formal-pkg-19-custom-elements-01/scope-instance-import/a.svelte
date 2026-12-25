<svelte:options
	customElement={{
		tag: 'ce-f-p1901-scope-instance-import-a',
		shadow: { mode: M },
		extend: mixin
	}}
/>

<script>
	import { MODE as M, mixin } from './lib.js';
	let { p } = $props();
	const show = (v) => typeof v + ':' + String(v);
</script>

<p>{['p=' + show(p)].join('|')}</p>
