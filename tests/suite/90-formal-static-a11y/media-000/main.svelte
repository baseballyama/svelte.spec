<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<video src="v"></video>
<video src="v"><track kind="captions"></video>
<video src="v"><track kind="subtitles"></video>
<video src="v"><track></video>
<video src="v"><track kind={x}></video>
<video src="v"><track {...x}></video>
<video src="v"><track kind="subtitles"><track kind="captions"></video>
<video src="v">{#if x}<track kind="captions">{/if}</video>
<video src="v"><track KIND="captions"></video>
<video src="v" muted></video>
<video src="v" muted={x}></video>
<video src="v" aria-hidden="true"></video>
<video src="v" aria-hidden="false"></video>
<video src="v" aria-hidden={x}></video>
<video></video>
<video src={x}></video>
<video src="v" {...x}></video>
