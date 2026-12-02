<script>
	let visible = $state(false);

	function foo(node, _params, options) {
		node.dataset.directions = options.direction;
		return (opts) => {
			node.dataset.directions += ',' + opts.direction;
			return { duration: 10 };
		};
	}
</script>

<button onclick={() => (visible = !visible)}>toggle</button>

{#if visible}
	<div id="both-in" transition:foo></div>
	<div id="in" in:foo></div>
{/if}
{#if !visible}
	<div id="out" out:foo></div>
	<div id="both-out" transition:foo={{ duration: 500 }}></div>
{/if}
