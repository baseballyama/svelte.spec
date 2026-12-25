<svelte:options
	customElement={{
		tag: 'ce-f-p1901-shadow-open-b',
		shadow: 'open',
		extend: (C) => { globalThis.__p1901_calls.push(C); const K0 = class extends C { attachShadow(init) { (this.__calls ??= []).push([1, init]); return super.attachShadow(init); } }; return K0; }
	}}
/>

<script>
	let { p } = $props();
	const show = (v) => typeof v + ':' + String(v);
</script>

<p>{['p=' + show(p)].join('|')}</p>
