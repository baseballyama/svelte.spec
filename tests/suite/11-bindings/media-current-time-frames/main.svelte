<script module>
	import './setup.js';
</script>

<script>
	let time = $state();
</script>

<video bind:currentTime={time}></video>
<output>{time}</output>
