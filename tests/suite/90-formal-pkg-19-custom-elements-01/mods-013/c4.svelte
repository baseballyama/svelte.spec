<svelte:options
	customElement={{
		tag: 'ce-f-p1901-mods-013-a',
		shadow: { mode: own, delegatesFocus: false },
		extend: (C) => { globalThis.__p1901_calls.push(C); return 0; }
	}}
/>

<script module>
	export let own = 'open';
	console.log('c4');
</script>

<script>
	import { closed, mix as mixin } from './lib.js';
	let local = 1;
	let { p } = $props();
	const show = (v) => typeof v + ':' + String(v);
</script>

<p>{['p=' + show(p)].join('|')}</p>
