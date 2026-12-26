<script>
	let shown = $state(false);
	const object = {};
</script>

<section tabindex={shown ? 1 : 0}></section>
{#if shown}<section is={undefined} foo={object}></section>{/if}
<button onclick={() => (shown = true)}>show</button>
