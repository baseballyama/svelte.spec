<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
	const onclick = f;
</script>

<my-element role="button" onclick={f}>x</my-element>
<my-element onclick={f}>x</my-element>
<my-element aria-hidden="yes">x</my-element>
<my-element scope="row">x</my-element>
