<script>
	const probe = (v) => () => {
		console.log('+' + v);
		return () => console.log('-' + v);
	};
	let a = $state(1);
</script>

{@render s(1)}{#if s}<em>s</em>{/if}<p><b>{@render s(2)}</b></p>{#if a}{@render s(a)}{#each [4, 5] as n}{@render s(n)}{/each}{/if}{#snippet user()}{@render s(6)}{/snippet}{@render user()}
{#snippet s(p)}<i>{p}</i>{/snippet}<div>{@render t()}{@render (a > 1 ? t : s)(7)}{#snippet t()}<u>t{@render s(8)}</u>{/snippet}</div><button onclick={() => { a += 1 }}>x</button>
