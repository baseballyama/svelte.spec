<script>
	let boxes = $state([{ w: 2, h: 3 }]);
</script>

<button onclick={() => boxes[0].w++}>grow</button>
{#each boxes as box}
	<p>{area} {w}x{h}</p>
	{@const area = box.w * box.h}
	{@const { w, h } = box}
{/each}
