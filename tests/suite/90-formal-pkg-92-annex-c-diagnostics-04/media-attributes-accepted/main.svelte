<script>
	let { x, tag, rest, Comp } = $props();
	let v = $state();
	function f() {}
</script>

<video {...rest}></video>
<video src="v" {...rest}></video>
<video></video>
<video SRC="v"></video>
<video srcobject={x}></video>
<video src="v" muted></video>
<video src="v" muted={x}></video>
<video src="v" muted="false"></video>
<video src="v" aria-hidden="true"></video>
<video><source src="s"></video>
<audio src="v"></audio>
<svelte:element this={'video'} src="v"></svelte:element>
<my-video src="v"></my-video>
