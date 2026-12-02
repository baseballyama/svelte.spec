<script>
	let x = false;
	let y = 1;

	function foo(node) {
		return {
			duration: 100,
			tick: (t, u) => {
				node.dataset.t = String(t);
				node.dataset.u = String(u);
			}
		};
	}
</script>

<button on:click={() => (x = !x)}>x</button>
<button on:click={() => y++}>y</button>

{#if x}
	{#key y}
		<div transition:foo|local>{y}</div>
	{/key}
{/if}
