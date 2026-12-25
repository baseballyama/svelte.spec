<svelte:options
	customElement={{
		tag: 'ce-f-p1901-mods-015-b',
		shadow: 'none',
		extend: (C) => { globalThis.__p1901_calls.push(C); console.log(closed); const K0 = class extends C { y = 6; n() { return 'member 35'; } static s = 'member 36'; }; return K0; }
	}}
/>

<script module>
	export let own = 'open';
	console.log('c5');
</script>

<script>
	import { closed, mix as mixin } from './lib.js';
	let local = 1;
	let { p } = $props();
	const show = (v) => typeof v + ':' + String(v);
</script>

<p>{['p=' + show(p)].join('|')}</p>
