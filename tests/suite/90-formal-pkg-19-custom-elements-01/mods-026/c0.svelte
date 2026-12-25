<svelte:options
	customElement={{
		tag: 'ce-f-p1901-mods-026-b',
		shadow: { mode: 'closed', delegatesFocus: true },
		extend: (C) => { globalThis.__p1901_calls.push(C); console.log(typeof local); console.log(own); own = 'late'; return C; }
	}}
/>

<script module>
	export let own = 'open';
	console.log('c0');
	own = 'closed';
</script>

<script>
	import { closed, mix as mixin } from './lib.js';
	let local = 1;
	let { p } = $props();
	const show = (v) => typeof v + ':' + String(v);
</script>

<p>{['p=' + show(p)].join('|')}</p>
