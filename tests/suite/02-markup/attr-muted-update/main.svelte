<script>
	let muted = $state(false);
</script>

<audio {muted}></audio>
<video {...{ muted }}></video>
<button onclick={() => (muted = !muted)}>go</button>
