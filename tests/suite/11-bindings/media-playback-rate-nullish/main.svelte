<script>
	let rate = $state();
	let volume = $state();
</script>

<video bind:playbackRate={rate} bind:volume></video>
<output>{String(rate)} {String(volume)}</output>
