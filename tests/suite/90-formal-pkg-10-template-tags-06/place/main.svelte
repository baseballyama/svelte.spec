<script>
	const probe = (v) => () => {
		console.log('+' + v);
		return () => console.log('-' + v);
	};
	let a = $state('1');
</script>

{#snippet s(p)}<i>{p}</i>{p}{/snippet}{#snippet none()}{/snippet}
<p>x{@render s(a)}y</p><p>{@render s('f')}<b>m</b>{@render s('l')}</p>{@render s('r')}{@render s('t')}{@render none()}<u>e</u>
{#if a}<p>{@render s('if')}</p>{/if}{#each [1, 2] as n}{@render s(n)}<hr />{/each}<button onclick={() => { a = '2' }}>x</button>
