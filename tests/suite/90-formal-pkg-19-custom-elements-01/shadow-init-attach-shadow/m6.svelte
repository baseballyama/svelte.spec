<svelte:options
	customElement={{
		tag: 'ce-f-p1901-shadow-init-attach-shadow-m6',
		shadow: { mode: 'open', delegatesFocus: true },
		extend: (C) => { globalThis.__p1901_calls.push(C); const K0 = class extends C { x = 6; attachShadow(init) { (this.__calls ??= []).push([6, init]); return (this.__other = document.createElement('div')); } }; const K1 = class extends K0 {}; return K1; }
	}}
/>

<script>
	let { p } = $props();
	const show = (v) => typeof v + ':' + String(v);
</script>

<p>{['p=' + show(p)].join('|')}</p>
