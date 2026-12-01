<script>
	let time = $state();
	let t2 = $state(5);
</script>

<video bind:currentTime={time}></video>
<video bind:currentTime={t2}></video>
<button onclick={() => (t2 = 8)}>seek</button>
<output>{time} {t2}</output>
