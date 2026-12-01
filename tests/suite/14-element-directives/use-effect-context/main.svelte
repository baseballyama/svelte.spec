<script>
	let show = $state(true);
	let color = $state('red');
	function paint(node) {
		console.log('action');
		$effect(() => {
			node.setAttribute('data-color', color);
			console.log('effect', color);
			return () => console.log('teardown', color);
		});
	}
</script>

<button onclick={() => (color = 'blue')}>color</button>
<button onclick={() => (show = false)}>hide</button>
{#if show}
	<p use:paint>text</p>
{/if}
