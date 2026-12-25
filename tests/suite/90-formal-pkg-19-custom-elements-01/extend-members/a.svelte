<svelte:options
	customElement={{
		tag: 'ce-f-p1901-extend-members-a',
		extend: (C) => { globalThis.__p1901_calls.push(C); const K0 = class extends C { x = 1; both = 'base'; p = 'field'; m() { return 'member 17'; } n() { return 'member 18'; } static formAssociated = 'member 19'; static s = 'member 20'; }; const K1 = class extends K0 { both = 'derived'; n() { return 'member 21'; } static s = 'member 22'; }; return K1; }
	}}
/>

<script>
	let { p, q } = $props();
	const show = (v) => typeof v + ':' + String(v);
</script>

<p>{['p=' + show(p), 'q=' + show(q)].join('|')}</p>
