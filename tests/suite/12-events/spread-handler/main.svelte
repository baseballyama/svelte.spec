<script>
	let section;
	$effect(() => {
		section.addEventListener('click', () => console.log('native click'));
		section.addEventListener('ping', () => console.log('native ping'));
	});
	const handlers = {
		onclick: () => console.log('spread click'),
		onping: () => console.log('spread ping'),
		onkeydowncapture: (e) => console.log('spread keydown capture', e.eventPhase)
	};
</script>

<section bind:this={section}>
	<p {...handlers}><span>x</span></p>
</section>
