<svelte:options
	customElement={{
		tag: 'ce-f-p1901-element-of-extend-e',
		extend: (C) => { globalThis.__p1901_calls.push(C); return class extends HTMLElement {}; }
	}}
/>

<script>
	let {  } = $props();
	const show = (v) => typeof v + ':' + String(v);
</script>

<p>{[].join('|')}</p>
