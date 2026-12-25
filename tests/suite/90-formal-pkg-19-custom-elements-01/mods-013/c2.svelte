<svelte:options
	customElement={{
		shadow: { mode: 'open', delegatesFocus: true },
		extend: (C) => { globalThis.__p1901_calls.push(C); console.log(closed); const K0 = class extends C { n() { return 'member 33'; } }; return K0; }
	}}
/>

<script module>
	export let own = 'closed';
	console.log('c2');
</script>

<script>
	import { closed, mix as mixin } from './lib.js';
	let local = 1;
	let { p } = $props();
	const show = (v) => typeof v + ':' + String(v);
</script>

<p>{['p=' + show(p)].join('|')}</p>
