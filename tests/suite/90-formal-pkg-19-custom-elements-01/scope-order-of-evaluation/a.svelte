<svelte:options
	customElement={{
		tag: 'ce-f-p1901-scope-order-of-evaluation-a',
		shadow: { mode: m },
		extend: (C) => { globalThis.__p1901_calls.push(C); console.log(n); m = 'closed'; console.log(m); return C; }
	}}
/>

<script module>
	export let m = 'open';
	export let n = 1;
	n = 2;
	console.log(n);
	n = 3;
</script>

<script>
	let { p } = $props();
	const show = (v) => typeof v + ':' + String(v);
</script>

<p>{['p=' + show(p)].join('|')}</p>
