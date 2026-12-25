<svelte:options
	customElement={{
		tag: 'ce-f-p1901-scope-shadow-before-extend-a',
		shadow: { mode: m, x: ext = (C) => { globalThis.__p1901_calls.push(C); console.log('new'); console.log(m); const K0 = class extends C { hi() { return 'member 23'; } }; return K0; }, y: typeof ext },
		extend: ext
	}}
/>

<script module>
	export let m = 'closed';
	export let ext = (C) => { globalThis.__p1901_calls.push(C); console.log('old'); return C; };
</script>

<script>
	let { p } = $props();
	const show = (v) => typeof v + ':' + String(v);
</script>

<p>{['p=' + show(p)].join('|')}</p>
