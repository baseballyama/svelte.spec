<script>
	let { x, tag } = $props();
	let v = $state('');
	function f() {}
</script>

<div onclickcapture={f}>x</div>
<div role="button" onclickcapture={f}>x</div>
<div role="presentation" onclickcapture={f}>x</div>
<li onclickcapture={f}>x</li>
<button onclickcapture={f}>x</button>
<div aria-hidden="true" onclickcapture={f}>x</div>
<div onclickcapture={f} onfocus={f} onblur={f}>x</div>
<svelte:element this={tag} onclickcapture={f}>x</svelte:element>
