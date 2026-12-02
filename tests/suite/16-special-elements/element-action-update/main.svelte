<script>
	let tag = $state('h1');
	let opt = $state('opt1');
	function foo(node, { tag, opt }) {
		console.log(`create ${node.localName} ${tag},${opt}`);
		return {
			update: ({ tag, opt }) => console.log(`update ${tag},${opt}`),
			destroy: () => console.log('destroy')
		};
	}
</script>

<svelte:element this={tag} use:foo={{ tag, opt }}>tag is {tag}.</svelte:element>
<button onclick={() => (opt = 'opt2')}>opt</button>
<button onclick={() => (tag = 'h2')}>h2</button>
<button onclick={() => (tag = false)}>none</button>
