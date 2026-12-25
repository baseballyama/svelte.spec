<script>
	let { x, tag, rest, Comp } = $props();
	let v = $state();
	function f() {}
</script>

<video src="v"></video>
<video src="v">x</video>
<video src="v"><track></video>
<video src="v"><track kind="Captions"></video>
<video src="v"><track kind=" captions"></video>
<video src="v"><track kind="subtitles"></video>
<video src="v"><track kind=""></video>
<video src="v"><track kind></video>
<video src="v"><track kind={x}></video>
<video src="v"><track kind="{x}"></video>
<video src="v"><track kind={'captions'}></video>
<video src="v"><track KIND="captions"></video>
<video src="v"><track label="captions"></video>
<video src="v"><track use:f></video>
<video src="v"><track><track kind="captions"></video>
<video src="v"><track kind="subtitles"><track {...rest}></video>
<video src="v">{#if x}<track kind="captions">{/if}</video>
<video src="v"><b><track kind="captions"></b></video>
<video src="v"><svelte:element this={'track'} kind="captions"></svelte:element></video>
<video src="v"><my-track kind="captions"></my-track></video>
<video src="v"><source kind="captions"></video>
<video src="v">{@render x()}</video>
