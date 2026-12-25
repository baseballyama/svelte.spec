<svelte:options
	customElement={{
		tag: 'ce-f-p1901-mods-018-b',
		shadow: 'none',
		extend: (C) => { globalThis.__p1901_calls.push(C); console.log(typeof local); console.log(own); own = 'late'; return C; }
	}}
/>

<script module>
	export let own = 'closed';
	console.log('c5');
	own = 'open';
</script>

<script>
	import { closed, mix as mixin } from './lib.js';
	let local = 1;
	let { q, p } = $props();
	const show = (v) => typeof v + ':' + String(v);
</script>

<p>{['q=' + show(q), 'p=' + show(p)].join('|')}</p>
