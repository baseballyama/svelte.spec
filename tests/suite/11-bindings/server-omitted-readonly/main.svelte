<script>
	let cw = $state(1);
	let ch = $state(2);
	let ow = $state(3);
	let oh = $state(4);
	let duration = $state(5);
	let buffered = $state(6);
	let seekable = $state(7);
	let played = $state(8);
	let paused = $state(true);
	let volume = $state(0.5);
	let value = $state('/some/file');
	let indeterminate = $state(true);
	let focused = $state(true);
	let w = $state(9);
	let rect = $state(10);
</script>

<div bind:clientWidth={cw} bind:clientHeight={ch} bind:offsetWidth={ow} bind:offsetHeight={oh} bind:contentRect={rect} bind:focused></div>
<audio bind:duration bind:buffered bind:seekable bind:played bind:paused bind:volume></audio>
<video bind:videoWidth={w} bind:currentTime={duration}></video>
<input type="file" bind:value />
<input type="checkbox" bind:indeterminate />
<img alt="" bind:naturalWidth={w} />
