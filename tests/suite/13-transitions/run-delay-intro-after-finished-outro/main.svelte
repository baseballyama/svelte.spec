<script>
	let items = $state([1, 2, 3]);

	function t(node, item) {
		return {
			delay: 50,
			duration: item === 2 ? 10 : 200,
			css: (t) => `opacity: ${t}`,
			tick: (t, u) => item === 2 && console.log(`${t} ${u}`)
		};
	}
</script>

<button onclick={() => (items = [1])}>remove</button>
<button onclick={() => (items = [1, 2])}>restore 2</button>

{#each items as item (item)}
	<p id="p{item}" transition:t={item}>{item}</p>
{/each}
