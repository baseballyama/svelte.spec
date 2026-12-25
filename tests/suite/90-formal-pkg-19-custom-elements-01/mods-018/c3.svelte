<svelte:options
	customElement={{
		tag: 'ce-f-p1901-mods-018-d',
		shadow: { mode: 'closed', delegatesFocus: true },
		extend: (C) => { globalThis.__p1901_calls.push(C); throw 'no'; return C; }
	}}
/>

<script module>
	export let own = 'closed';
	console.log('c3');
	own = 'closed';
</script>

<script>
	import { closed, mix as mixin } from './lib.js';
	let local = 1;
	let { p } = $props();
	const show = (v) => typeof v + ':' + String(v);
</script>

<p>{['p=' + show(p)].join('|')}</p>
