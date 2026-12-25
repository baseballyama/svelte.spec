<script>
	let { x, tag, rest } = $props();
	function f() {}
</script>

<input tabindex="">
<input tabindex=" ">
<input tabindex="	
">
<input tabindex="0">
<input tabindex="-0">
<input tabindex="-Infinity">
<input tabindex="infinity">
<input tabindex="NaN">
<input tabindex="-0x1">
<input tabindex="1_000">
<input tabindex="1n">
<input tabindex="1,5">
<input tabindex="1 2">
<input tabindex="٧">
<input tabindex="abc">
<input tabindex="true">
<input tabindex={1}>
<input tabindex={x}>
<input tabindex="{1}">
<input tabindex="1{x}">
<input tab-index="1">
