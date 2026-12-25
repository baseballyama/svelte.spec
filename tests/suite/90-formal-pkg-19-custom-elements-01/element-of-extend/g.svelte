<svelte:options
	customElement={{
		tag: 'ce-f-p1901-element-of-extend-g',
		extend: (C) => { globalThis.__p1901_calls.push(C); return saved; }
	}}
/>

<script>
	import { saved } from './f.svelte';
	let {  } = $props();
	const show = (v) => typeof v + ':' + String(v);
</script>

<p>{[].join('|')}</p>
