<svelte:options
	customElement={{
		tag: 'ce-f-p1901-scope-instance-binding-unresolved-a',
		extend: (C) => { globalThis.__p1901_calls.push(C); console.log(typeof MODE); console.log(typeof ext); return C; }
	}}
/>

<script>
	let MODE = 'open';
	let ext = null;
	let { p } = $props();
	const show = (v) => typeof v + ':' + String(v);
</script>

<p>{['p=' + show(p)].join('|')}</p>
