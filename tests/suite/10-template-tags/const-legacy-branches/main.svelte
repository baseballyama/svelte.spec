<script>
	let boxes = [{ width: 3, height: 4 }, { width: 5, height: 7 }];
	let a = 3;
	function pop() {
		boxes = boxes.slice(0, -1);
		a = 10;
	}
</script>

<button on:click={pop}>pop</button>
{#if boxes.length === 2}
	{@const box1 = boxes[0]}
	{@const { width, height } = box1}
	<p>two {width}x{height} {a + 1}</p>
{:else if boxes.length === 1}
	{@const { width, height } = boxes[0]}
	<p>one {width}x{height} {a + 1}</p>
{:else}
	{@const length = boxes.length}
	<p>none {length}</p>
{/if}
{#each boxes as box}
	{@const area = box.width * box.height + a}
	<i>{area}</i>
{:else}
	{@const double = a + a}
	<b>{double}</b>
{/each}
