<script>
	let volume = $state();
	let muted = $state();
	let v2 = $state(0.25);
	let m2 = $state(true);
</script>

<audio bind:volume bind:muted></audio>
<audio bind:volume={v2} bind:muted={m2}></audio>
<button onclick={() => { v2 = '0.5'; m2 = 0; }}>change</button>
<output>{volume} {muted} {v2} {m2}</output>
