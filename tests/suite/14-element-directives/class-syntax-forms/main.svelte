<script>
	let active = $state(true);
	let tag = $state('div');
</script>

<div class:a={active}></div>
<div class:a="{active}"></div>
<div class:a = {active}></div>
<div class:active></div>
<div class:a|x|y={active}></div>
<div class="b" class:b={active} class:c={!active}></div>
<svelte:element this={tag} class:a={active} />
