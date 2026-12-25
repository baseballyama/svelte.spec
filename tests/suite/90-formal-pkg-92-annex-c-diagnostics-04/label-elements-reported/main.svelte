<script>
	let { x, tag, rest, Comp } = $props();
	let v = $state();
	function f() {}
</script>

<label><fieldset></fieldset></label>
<label><form></form></label>
<label><optgroup></optgroup></label>
<label><option></option></label>
<label><datalist></datalist></label>
<label><details></details></label>
<label><object title="t"></object></label>
<label><canvas></canvas></label>
<label><audio></audio></label>
<label><a href="/" title="t"></a></label>
<label><span></span></label>
<label><span tabindex="0" role="textbox"></span></label>
<label><span contenteditable></span></label>
<label><my-input></my-input></label>
<label></label>
<label>x</label>
<label>{x}</label>
<label>{@html x}</label>
<label><!-- <input> --></label>
<label><svelte:boundary></svelte:boundary></label>
<label><img alt="a"></label>
<label>{@debug x}</label>
<label>{const c = 1}</label>
<label><script><input></script></label>
<label><style>input {}</style></label>
