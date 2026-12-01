<script>
	let section;
	$effect(() => {
		section.addEventListener('click', () => console.log('native click'));
		section.addEventListener('ping', () => console.log('native ping'));
	});
	function make() {
		console.log('evaluated');
		return () => console.log('ping');
	}
</script>

<section bind:this={section}>
	<svelte:element this={'p'} onclick={() => console.log('click')} onping={make()} onclickcapture={() => console.log('capture')}></svelte:element>
</section>
