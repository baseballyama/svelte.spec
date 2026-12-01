<script>
	function a() {}
	function f() {}
</script>

<img alt="attach" {@attach a} />
<svelte:element this={'img'} alt="element" onload={f} />
