<svelte:options runes />

<script>
	let c = $state(0);
	let d = $derived(c * 10);
	let o = $state({ n: 0, list: ['a'] });
	function bump() {
		c += 1;
		o.n += 1;
		o.list.push('b');
		return '';
	}
</script>

<p>{c}</p>
<p>{d}</p>
<p title={String(o.n)}>{o.n} {o.list.join()}</p>
{bump()}
<p>{c}</p>
<p>{o.n} {o.list.join()}</p>
