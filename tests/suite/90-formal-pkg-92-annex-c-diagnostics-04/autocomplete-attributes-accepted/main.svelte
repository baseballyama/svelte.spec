<script>
	let { x, tag, rest, Comp } = $props();
	let v = $state();
	function f() {}
</script>

<input type="text" autocomplete="">
<input type="text" autocomplete={x}>
<input type="text" autocomplete="{x}">
<input type="text" autocomplete="bogus {x}">
<input type="text" autocomplete={'bogus'}>
<input type="text" AUTOCOMPLETE="bogus">
<input type="text">
<input autocomplete="bogus">
<input autocomplete>
<input TYPE="text" autocomplete="bogus">
<input {...rest} type="text" autocomplete="name">
<input {...rest} autocomplete="bogus">
<select type="text" autocomplete="bogus"></select>
<textarea type="text" autocomplete="bogus"></textarea>
<form type="text" autocomplete="bogus"></form>
<my-input type="text" autocomplete="bogus"></my-input>
<svelte:element this={'input'} type="text" autocomplete="bogus"></svelte:element>
