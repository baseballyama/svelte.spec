<script>
	let x = $state(false);

	function foo(node) {
		return { duration: 400, tick: (t) => (node.dataset.t = String(t)) };
	}
</script>

<button onclick={() => (x = true)}>x</button>

{#if x}
	<div id="yes" in:foo>yes</div>
{:else}
	<div id="no" in:foo|global>no</div>
{/if}
