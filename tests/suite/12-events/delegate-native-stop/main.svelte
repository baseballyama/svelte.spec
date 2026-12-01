<script>
	let section;
	$effect(() => {
		const stop = (e) => e.stopPropagation();
		section.addEventListener('click', stop);
		return () => section.removeEventListener('click', stop);
	});
</script>

<div onclick={() => console.log('outer')}>
	<section bind:this={section}>
		<button onclick={() => console.log('button')}>x</button>
	</section>
</div>
