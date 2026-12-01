<script>
	let rate = $state(2);
</script>

<video bind:playbackRate={rate}></video>
<button onclick={() => (rate = 0.5)}>slow</button>
<output>{rate}</output>
