<script>
	let on = $state(true);
</script>

<button onclick={() => (on = !on)}>toggle</button>
<div class="base" class:on class:off={!on}></div>
