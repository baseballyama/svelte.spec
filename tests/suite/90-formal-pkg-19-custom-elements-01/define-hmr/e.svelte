<svelte:options
	customElement={{
		extend: (C) => { globalThis.__p1901_calls.push(C); console.log('e'); return C; }
	}}
/>

<script>
	let {  } = $props();
	const show = (v) => typeof v + ':' + String(v);
</script>

<p>{[].join('|')}</p>
