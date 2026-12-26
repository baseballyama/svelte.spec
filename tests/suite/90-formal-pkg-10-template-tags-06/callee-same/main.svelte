<script>
	const probe = (v) => () => {
		console.log('+' + v);
		return () => console.log('-' + v);
	};
	let n = $state(1);
</script>

{#snippet a(p)}<i {@attach probe('a')}>{p}</i>{/snippet}{#snippet b(p)}<b {@attach probe('b')}>{p}</b>{/snippet}
{@render (n < 3 ? a : b)(n)}<button onclick={() => { n += 1 }}>x</button>
