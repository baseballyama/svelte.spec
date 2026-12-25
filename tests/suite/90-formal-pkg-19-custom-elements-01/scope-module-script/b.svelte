<svelte:options
	customElement={{
		tag: 'ce-f-p1901-scope-module-script-b',
		extend: (C) => { globalThis.__p1901_calls.push(C); console.log(MODE); return C; }
	}}
/>

<script>
	import { MODE } from './a.svelte';
	let {  } = $props();
	const show = (v) => typeof v + ':' + String(v);
</script>

<p>{[].join('|')}</p>
