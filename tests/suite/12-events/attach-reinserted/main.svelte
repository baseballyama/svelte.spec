<script>
	let show = $state(false);
	let n = $state(0);
</script>

<button class="toggle" onclick={() => (show = !show)}>toggle</button>
{#if show}
	<button class="inner" onclick={() => console.log('click', n)}>inner</button>
	<p onping={() => console.log('ping', n)}></p>
{/if}
<button class="inc" onclick={() => n++}>inc</button>
