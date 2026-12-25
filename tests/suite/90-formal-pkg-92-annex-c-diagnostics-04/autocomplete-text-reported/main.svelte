<script>
	let { x, tag, rest, Comp } = $props();
	let v = $state();
	function f() {}
</script>

<input type="text" autocomplete="n&#xE4;me">
<input type="text" autocomplete="home&#x200B;tel">
<input type="text" autocomplete="&#x200B;">
<input type="text" autocomplete="home,tel">
<input type="text" autocomplete="home-tel">
<input type="text" autocomplete="na me">
