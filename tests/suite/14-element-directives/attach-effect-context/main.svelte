<script>
	let color = $state('red');
	let show = $state(true);
</script>

<button onclick={() => (color = 'blue')}>color</button>
<button onclick={() => (show = false)}>hide</button>
{#if show}
	<canvas
		{@attach (canvas) => {
			console.log('setup');
			$effect(() => {
				canvas.title = color;
				console.log('paint', color);
				return () => console.log('unpaint', color);
			});
			return () => console.log('cleanup');
		}}
	></canvas>
{/if}
