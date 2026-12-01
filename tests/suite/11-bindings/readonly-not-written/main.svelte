<script>
	let w = $state();
	let focused = $state();
</script>

<video bind:videoWidth={w}></video>
<input bind:focused />
<button onclick={() => { w = 99; focused = true; }}>set</button>
