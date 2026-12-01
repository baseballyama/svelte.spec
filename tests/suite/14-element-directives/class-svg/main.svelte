<script>
	let on = $state(true);
</script>

<button onclick={() => (on = !on)}>toggle</button>
<svg><circle class="base" class:on class:off={!on}></circle></svg>
