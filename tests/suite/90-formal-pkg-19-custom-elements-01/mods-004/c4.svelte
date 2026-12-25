<svelte:options
	customElement={{
		tag: 'ce-f-p1901-mods-004-c',
		shadow: { mode: own, delegatesFocus: false },
		extend: (C) => { globalThis.__p1901_calls.push(C); throw 'no'; return C; }
	}}
/>

<script module>
	export let own = 'open';
	console.log('c4');
	throw 'stop';
</script>

<script>
	import { closed, mix as mixin } from './lib.js';
	let local = 1;
	let { q, p } = $props();
	const show = (v) => typeof v + ':' + String(v);
</script>

<p>{['q=' + show(q), 'p=' + show(p)].join('|')}</p>
