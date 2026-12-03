<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div ontouchmove={f}>x</div>
<div role="button" ontouchmove={f}>x</div>
<div role="presentation" ontouchmove={f}>x</div>
<li ontouchmove={f}>x</li>
<button ontouchmove={f}>x</button>
<div aria-hidden="true" ontouchmove={f}>x</div>
<div ontouchmove={f} onfocus={f} onblur={f}>x</div>
<svelte:element this={tag} ontouchmove={f}>x</svelte:element>
