<script>
	let volume = $state('abc');
	let rate = $state('abc');
	let time = $state('abc');
</script>

<video bind:volume bind:playbackRate={rate} bind:currentTime={time}></video>
<output>{volume} {rate} {time}</output>
