<svelte:options
	customElement={{
		tag: 'ce-f-p1901-define-hmr-g'
	}}
/>

<script module>
	customElements.define('ce-f-p1901-define-hmr-g', class extends HTMLElement {});
</script>

<script>
	let {  } = $props();
	const show = (v) => typeof v + ':' + String(v);
</script>

<p>{[].join('|')}</p>
