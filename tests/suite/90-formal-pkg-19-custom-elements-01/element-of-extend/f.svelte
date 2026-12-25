<svelte:options
	customElement={{
		tag: 'ce-f-p1901-element-of-extend-f',
		extend: (C) => { globalThis.__p1901_calls.push(C); saved = C; return C; }
	}}
/>

<script module>
	export let saved = null;
</script>

<script>
	let {  } = $props();
	const show = (v) => typeof v + ':' + String(v);
</script>

<p>{[].join('|')}</p>
