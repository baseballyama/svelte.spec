<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
	const onclick = f;
</script>

<div role="" onclick={f}>x</div>
<div role=" " onclick={f}>x</div>
<div role={x} onclick={f}>x</div>
<div role onclick={f}>x</div>
<div role="{x}" onclick={f}>x</div>
<div role="a{x}" onclick={f}>x</div>
