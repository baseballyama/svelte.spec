<svelte:options
	customElement={{
		extend: (C) => { globalThis.__p1901_calls.push(C); return 5; }
	}}
/>

<script>
	let {  } = $props();
	const show = (v) => typeof v + ':' + String(v);
</script>

<p>{[].join('|')}</p>
