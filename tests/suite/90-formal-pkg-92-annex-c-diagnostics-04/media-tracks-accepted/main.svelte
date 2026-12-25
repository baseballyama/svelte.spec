<script>
	let { x, tag, rest, Comp } = $props();
	let v = $state();
	function f() {}
</script>

<video src="v"><track kind="captions"></video>
<video src="v"><track kind='captions'></video>
<video src="v"><track kind=captions></video>
<video src="v"><track kind="capti&#111;ns"></video>
<video src="v"><track {...rest}></video>
<video src="v"><track kind="subtitles" {...rest}></video>
<video src="v"><track kind="captions"><track></video>
<video src="v">x<source src="s"><!-- c --><track kind="captions"></video>
<video src="v">{#if x}<track>{/if}<track kind="captions"></video>
