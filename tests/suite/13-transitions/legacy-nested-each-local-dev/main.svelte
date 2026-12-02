<script>
	export let rows = [1, 2];
	export let cols = ['a', 'b'];
	let visible = false;

	function foo(node) {
		console.log('called');
		return { duration: 100, tick: (t) => (node.dataset.t = String(t)) };
	}
</script>

<button on:click={() => (visible = !visible)}>toggle</button>

{#if visible}
	{#each rows as row}
		<div out:foo class="row">
			{#each cols as col}
				<div out:foo class="cell">{row}, {col}</div>
			{/each}
		</div>
	{/each}
{/if}
