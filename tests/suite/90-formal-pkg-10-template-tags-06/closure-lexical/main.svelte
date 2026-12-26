<script>
	const probe = (v) => () => {
		console.log('+' + v);
		return () => console.log('-' + v);
	};
	let a = $state('block');
</script>

{#snippet s()}<i>{a}{@render t()}</i>{/snippet}{#snippet t()}<b>outer t</b>{/snippet}
{#each ['tag'] as a}{#snippet t()}<b>inner t{a}</b>{/snippet}{@render s()}{@render t()}{/each}<button onclick={() => { a = 'changed' }}>x</button>
