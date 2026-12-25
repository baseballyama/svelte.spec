<svelte:options
	customElement={{
		tag: 'ce-f-p1901-scope-module-script-a',
		shadow: { mode: MODE, delegatesFocus: focus },
		extend: (C) => { globalThis.__p1901_calls.push(C); console.log(MODE); console.log(typeof local); console.log(typeof fn); console.log(P1901_G); console.log(X); MODE = 'changed'; console.log(MODE); const K0 = class extends C { hi() { return 'member 10'; } }; return K0; }
	}}
/>

<script module>
	export let MODE = 'open';
	export let focus = false;
	export let X = 'module';
	console.log('first');
	MODE = 'closed';
	console.log('last');
</script>

<script>
	let local = 1;
	let fn = 2;
	let P1901_G = 'instance';
	let X = 'instance';
	let { p } = $props();
	const show = (v) => typeof v + ':' + String(v);
</script>

<p>{['p=' + show(p)].join('|')}</p>
