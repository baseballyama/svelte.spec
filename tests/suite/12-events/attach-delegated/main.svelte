<script>
	let section;
	$effect(() => {
		section.addEventListener('click', () => console.log('native ancestor'));
		section.addEventListener('click', () => console.log('native ancestor capture'), true);
	});
</script>

<section bind:this={section}>
	<button onclick={() => console.log('onclick')}>x</button>
</section>
