<script>
	let items = [];
	let version = 0;
	const orders = [[1, 2, 3], [3, 2, 1], [1, 2, 3]];
	let step = 0;
	function next() {
		version += 1;
		items = orders[step++].map((id) => ({ id, label: `item${id}@v${version}` }));
	}
	function click(e, label, type) {
		console.log(label, type, e.defaultPrevented);
	}
</script>

<button class="next" on:click={next}>next</button>
{#each items as item (item.id)}
	<div>
		<button on:click={(e) => click(e, item.label, 'normal')}>n</button>
		<button on:click|preventDefault={(e) => click(e, item.label, 'modifier')}>m</button>
	</div>
{/each}
