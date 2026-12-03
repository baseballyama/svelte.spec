<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
	const onclick = f;
</script>

<div ROLE="button" onclick={f}>x</div>
<div Role="presentation" onclick={f}>x</div>
<div role="button" ROLE="link">x</div>
<li ROLE="listitem">x</li>
