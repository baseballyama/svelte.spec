<script>
	let { x, tag, rest, Comp } = $props();
	let v = $state();
	function f() {}
</script>

<video src="v"></video>
<video src=""></video>
<video src></video>
<video src={x}></video>
<video src="v" MUTED></video>
<video src="v" bind:muted={v}></video>
<video src="v" aria-hidden="false"></video>
<video src="v" aria-hidden={x}></video>
<video src="v" aria-hidden></video>
<video src="v" aria-label="l"></video>
<video src="v" autoplay></video>
