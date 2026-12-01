<script>
	let w = $state();
	let h = $state();
	let d = $state();
</script>

<video bind:videoWidth={w} bind:videoHeight={h} bind:duration={d}></video>
<output>{w} {h} {d}</output>
