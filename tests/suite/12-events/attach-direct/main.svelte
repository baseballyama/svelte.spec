<script>
	let section;
	$effect(() => {
		section.addEventListener('ping', () => console.log('native ancestor ping'));
		section.addEventListener('click', () => console.log('native ancestor click'));
	});
</script>

<section bind:this={section}>
	<p onping={() => console.log('onping')} onclickcapture={() => console.log('onclickcapture')}></p>
</section>
