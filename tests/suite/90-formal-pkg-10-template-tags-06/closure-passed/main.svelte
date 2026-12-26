<script>
	const probe = (v) => () => {
		console.log('+' + v);
		return () => console.log('-' + v);
	};
	let a = $state(1);
</script>

{#snippet wrap(content, a)}<p>{a}{@render content('w')}</p>{/snippet}
{#if true}{let n = $state(0)}{#snippet c(p)}<i>{p}{a}{n}</i>{/snippet}{@render wrap(c, 'own')}{@render c('d')}<button onclick={() => { n += 1 }}>x</button>{/if}<button onclick={() => { a += 1 }}>x</button>
