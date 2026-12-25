<script>
	let show = $state(true);
	let inner = $state(false);

	const action = (node, name) => {
		console.log('+' + name);
		return { destroy: () => console.log('-' + name) };
	};
	const attach = (name) => () => {
		console.log('+' + name);
		return () => console.log('-' + name);
	};
</script>

<button onclick={() => (inner = true)}>inner</button>
<button onclick={() => (show = false)}>hide</button>
{#if show}
	<svelte:element this={'section'} use:action={'dynamic 1'} {@attach attach('dynamic 2')}>
		<p use:action={'p'}>{#if inner}<b use:action={'b'}></b>{/if}</p>
	</svelte:element>
{/if}
