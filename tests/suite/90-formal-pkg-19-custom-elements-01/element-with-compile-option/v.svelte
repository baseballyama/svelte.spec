<svelte:options
	customElement={{
		tag: 'ce-f-p1901-element-with-compile-option-v'
	}}
/>

<script module>
	import Component_c from './c.svelte';
	customElements.define('ce-f-p1901-element-with-compile-option-c', Component_c.element);
</script>

<script>
	let {  } = $props();
	const show = (v) => typeof v + ':' + String(v);
</script>

<p>{[].join('|')}</p>
