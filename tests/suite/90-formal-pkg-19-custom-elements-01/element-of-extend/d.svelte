<svelte:options
	customElement={{
		tag: 'ce-f-p1901-element-of-extend-d',
		extend: (C) => { globalThis.__p1901_calls.push(C); return 5; }
	}}
/>

<script>
	let {  } = $props();
	const show = (v) => typeof v + ':' + String(v);
</script>

<p>{[].join('|')}</p>
