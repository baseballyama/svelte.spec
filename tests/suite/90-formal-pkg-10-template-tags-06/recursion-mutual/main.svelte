<script>
	const probe = (v) => () => {
		console.log('+' + v);
		return () => console.log('-' + v);
	};
	let n = $state(3);
</script>

{#snippet even(k)}{let s = $state(0)}<i>e{k}{s}<button onclick={() => { s += 1 }}>x</button>{#if k > 0}{@render odd(k - 1)}{/if}</i>{/snippet}
{#snippet odd(k)}<b>o{k}{#if k > 0}{@render even(k - 1)}{/if}</b>{/snippet}
{@render odd(n)}<button onclick={() => { n += 1 }}>x</button>
