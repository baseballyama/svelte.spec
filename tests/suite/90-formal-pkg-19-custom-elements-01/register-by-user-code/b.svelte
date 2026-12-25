<svelte:options
	customElement={{
		extend: (C) => { globalThis.__p1901_calls.push(C); const K0 = class extends C { x = 1; }; return K0; }
	}}
/>

<script>
	let {  } = $props();
	const show = (v) => typeof v + ':' + String(v);
</script>

<p>{[].join('|')}</p>
