<svelte:options
	customElement={{
		tag: 'ce-f-p1901-define-twice-g'
	}}
/>

<script module>
	customElements.define('ce-f-p1901-define-twice-g', class extends HTMLElement {});
	console.log('g');
</script>

<script>
	let {  } = $props();
	const show = (v) => typeof v + ':' + String(v);
</script>

<p>{[].join('|')}</p>
