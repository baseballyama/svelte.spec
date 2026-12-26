<script>
	const probe = (v) => () => {
		console.log('+' + v);
		return () => console.log('-' + v);
	};
	let a = $state('outer a');
	let b = $state('outer b');
</script>

{#snippet s(b, a)}<i>{a}/{b}</i>{/snippet}{#each ['item'] as a}{@const b = a + '!'}{@render s(a, b)}{/each}{@render s(a, b)}{@render s(b)}<button onclick={() => { a = 'new a' }}>x</button>
