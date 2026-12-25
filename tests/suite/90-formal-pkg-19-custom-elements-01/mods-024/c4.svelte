<svelte:options
	customElement={{
		extend: (C) => { globalThis.__p1901_calls.push(C); console.log(closed); const K0 = class extends C { y = 3; n() { return 'member 36'; } static s = 'member 37'; }; return K0; }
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
