<script>
	let buffered = $state('?');
	let seekable = $state('?');
	let played = $state('?');
	let seeking = $state('?');
	let ended = $state('?');
	let readyState = $state('?');
</script>

<audio bind:buffered bind:seekable bind:played bind:seeking bind:ended bind:readyState></audio>
<output>{JSON.stringify([buffered, seekable, played, seeking, ended, readyState])}</output>
